module DGamma.L2R44CanonicalCompare

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import Data.List.Quantifiers
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R23ChainWord
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R31QuietPrefix
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R41ReleaseScript
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleasePhase
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R42NormalWord
import DGamma.L2R42Normalize
import DGamma.L2R42NormalLaws
import DGamma.L2R42RosterOrder
import DGamma.L2R44SourceChoice
import DGamma.L2R44CanonicalRun

%default total
%unbound_implicits off

||| Phase evidence on the actual reached tape, at the physical source
||| release-window length. The catalog component remains conditional
||| per forced entry; the terminal root pack and total zero are real.
export
0 canonicalPhasesAtOriginalCut : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} -> {roots : List (Nat, Component key value world error)} ->
  {initial : SystemState Nat key value world error} -> {before : List Nat} -> {oldEnd : SystemState Nat key value world error} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (input : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem before oldEnd) ->
  (result : CanonicalReleaseReturn input) ->
  QuietPrefixReachedPhases Nat key world error value ne ke ((seed, comp) :: roots)
    (canonicalWhole input result) (transitionCount (ownerRosterTape stem) + length before)
canonicalPhasesAtOriginalCut {ne} {ke} {seed} {comp} {roots} {stem} input (actor ** result) =
  replace {p = QuietPrefixReachedPhases Nat key world error value ne ke ((seed, comp) :: roots)
    (canonicalWhole input (actor ** result))}
    (cong (transitionCount (ownerRosterTape stem) +)
      (sym (releaseOrderLength (anchoredReleaseScript actor (computedWord result)))))
    (normalizedPhases result)

||| Read the same selected actor from the two actual source decisions.
||| The hypotheses are readbacks of independent calls, not anchor equality.
export
0 sameReadbackActor : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} -> {roots : List (Nat, Component key value world error)} ->
  {initial : SystemState Nat key value world error} ->
  {leftWord, rightWord : List Nat} -> {leftEnd, rightEnd : SystemState Nat key value world error} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (left : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem leftWord leftEnd) ->
  (right : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem rightWord rightEnd) ->
  (0 intoRight : (actor : Nat) -> (0 present : Elem actor leftWord) -> Elem actor rightWord) ->
  (0 intoLeft : (actor : Nat) -> (0 present : Elem actor rightWord) -> Elem actor leftWord) ->
  (chosenL : ReleaseAnchorChoice ne source comp leftWord) -> (chosenR : ReleaseAnchorChoice ne source comp rightWord) ->
  (0 readL : chooseReleaseAnchor ne ke source comp leftWord = Just chosenL) ->
  (0 readR : chooseReleaseAnchor ne ke source comp rightWord = Just chosenR) ->
  fst (Subset.fst chosenL) = fst (Subset.fst chosenR)
sameReadbackActor {ne} {ke} {source} {comp} {leftWord} {rightWord} left right intoRight intoLeft (Element (actorL ** hitL) _) (Element (actorR ** hitR) _) readL readR =
  cong (\(actor ** _) => actor) (justInjective
    (trans (sym (cong (map (\(Element hit _) => hit)) readL))
      (trans (sourceChoicesAgree ne ke source comp leftWord rightWord
        (rosterDistinctWord (sourceRoster left)) (rosterDistinctWord (sourceRoster right)) intoRight intoLeft)
        (cong (map (\(Element hit _) => hit)) readR))))

||| Lift the existing fixed-anchor result law only after the actual
||| observed actor indices have been aligned. This is a consumer lemma.
export
0 observeAlignedCanonicals : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} -> {roots : List (Nat, Component key value world error)} ->
  {initial : SystemState Nat key value world error} ->
  {leftWord, rightWord : List Nat} -> {leftEnd, rightEnd : SystemState Nat key value world error} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (left : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem leftWord leftEnd) ->
  (right : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem rightWord rightEnd) ->
  (resultL : CanonicalReleaseReturn left) -> (resultR : CanonicalReleaseReturn right) ->
  (0 aligned : fst resultL = fst resultR) -> (0 intoRight : (actor : Nat) -> (0 present : Elem actor leftWord) -> Elem actor rightWord) ->
  (0 intoLeft : (actor : Nat) -> (0 present : Elem actor rightWord) -> Elem actor leftWord) ->
  (canonicalWord left resultL = canonicalWord right resultR,
   canonicalSnapshots left resultL = canonicalSnapshots right resultR,
   SameExternalOrchestration ne (canonicalWhole left resultL) (canonicalWhole right resultR))
observeAlignedCanonicals {ne} {ke} {owner} {seed} {comp} {ambient} {source} {leftWord} {rightWord} {stem}
    left right (actor ** actualL) (_ ** actualR) Refl intoRight intoLeft =
  sharedAnchoredResults ne ke owner actor seed comp ambient source leftWord rightWord (ownerRosterTape stem)
    (sourceRoute left) (sourceRoute right) (sourceRoster left) (sourceRoster right) intoRight intoLeft
    (sourceValid left) actualL actualR

||| Agreement of *two calls*: the exact native returns and their readback
||| equations coexist with the cross-run observations. No derivation or
||| proof-carrying state equality is part of this relation.
public export
record CanonicalAgreement {key, world, error : Type} {value : key -> Type}
  {ne : DecEq Nat} {ke : DecEq key} {owner, seed : Nat} {comp : Component key value world error}
  {ambient : world} {source : Registry Nat key value world error} {roots : List (Nat, Component key value world error)}
  {initial : SystemState Nat key value world error} {leftWord, rightWord : List Nat}
  {leftEnd, rightEnd : SystemState Nat key value world error}
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)}
  (left : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem leftWord leftEnd)
  (right : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem rightWord rightEnd) where
  constructor MkCanonicalAgreement
  returnedLeft : CanonicalReleaseReturn left
  returnedRight : CanonicalReleaseReturn right
  0 exactLeftCall : normalizeCanonicalRelease left = Just returnedLeft
  0 exactRightCall : normalizeCanonicalRelease right = Just returnedRight
  0 sameChosenActor : fst returnedLeft = fst returnedRight
  0 sameCanonicalWord : canonicalWord left returnedLeft = canonicalWord right returnedRight
  0 sameOrderedSnapshots : canonicalSnapshots left returnedLeft = canonicalSnapshots right returnedRight
  0 sameLiteralInputs : SameExternalOrchestration ne (canonicalWhole left returnedLeft) (canonicalWhole right returnedRight)

||| The source-only two-call theorem. Existence of support in one input
||| lifts to the other via the actual same-member rosters. Both outputs
||| are computed; choosing or comparing supplied outputs is not a premise.
export
0 canonicalCallsAgree : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} -> {roots : List (Nat, Component key value world error)} ->
  {initial : SystemState Nat key value world error} ->
  {leftWord, rightWord : List Nat} -> {leftEnd, rightEnd : SystemState Nat key value world error} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (left : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem leftWord leftEnd) ->
  (right : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem rightWord rightEnd) ->
  (0 intoRight : (actor : Nat) -> (0 present : Elem actor leftWord) -> Elem actor rightWord) ->
  (0 intoLeft : (actor : Nat) -> (0 present : Elem actor rightWord) -> Elem actor leftWord) ->
  (actor : Nat) -> (0 member : Elem actor leftWord) -> (0 overlap : SourceOverlap ne source comp actor) ->
  CanonicalAgreement left right
canonicalCallsAgree {ne} {ke} {source} {comp} {leftWord} {rightWord} left right intoRight intoLeft actor member overlap =
  case canonicalCallReturns left actor member overlap of
    (pickedL ** resultL ** (readL, callL, actorL)) =>
      case canonicalCallReturns right actor (intoRight actor member) overlap of
        (pickedR ** resultR ** (readR, callR, actorR)) =>
          showAgreement pickedL pickedR resultL resultR readL readR callL callR actorL actorR
  where
    0 showAgreement : (pickedL : ReleaseAnchorChoice ne source comp leftWord) ->
      (pickedR : ReleaseAnchorChoice ne source comp rightWord) ->
      (resultL : CanonicalReleaseReturn left) -> (resultR : CanonicalReleaseReturn right) ->
      (0 readL : chooseReleaseAnchor ne ke source comp leftWord = Just pickedL) ->
      (0 readR : chooseReleaseAnchor ne ke source comp rightWord = Just pickedR) ->
      (0 callL : normalizeCanonicalRelease left = Just resultL) ->
      (0 callR : normalizeCanonicalRelease right = Just resultR) ->
      (0 actorL : fst resultL = fst (Subset.fst pickedL)) -> (0 actorR : fst resultR = fst (Subset.fst pickedR)) ->
      CanonicalAgreement left right
    showAgreement pickedL pickedR resultL resultR readL readR callL callR actorL actorR =
      witnessed (trans actorL (trans (sameReadbackActor left right intoRight intoLeft pickedL pickedR readL readR) (sym actorR)))
      where
        0 witnessed : (0 same : fst resultL = fst resultR) -> CanonicalAgreement left right
        witnessed same = case observeAlignedCanonicals left right resultL resultR same intoRight intoLeft of
          (word, snapshots, external) => MkCanonicalAgreement resultL resultR callL callR same word snapshots external

||| The actual interpreter's output is a new presentation over the same
||| physical source, not a new lifetime or reached-registry assumption.
public export
0 returnedPresentation : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} -> {roots : List (Nat, Component key value world error)} ->
  {initial : SystemState Nat key value world error} ->
  {before : List Nat} -> {oldEnd : SystemState Nat key value world error} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (input : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem before oldEnd) ->
  (result : CanonicalReleaseReturn input) ->
  ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem
    (canonicalWord input result) (canonicalDestination input result)
returnedPresentation input (actor ** result) = MkReadyReleaseSource (reorderedRoute (nativeReturn result))
  (reorderedRoster (nativeReturn result)) (sourceValid input) (noEarlierRemove input)

||| Use the actual word program that generated the interpreter call; both
||| membership maps are then available for comparing a true second pass.
export
0 canonicalResultOrder : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} -> {roots : List (Nat, Component key value world error)} ->
  {initial : SystemState Nat key value world error} ->
  {before : List Nat} -> {oldEnd : SystemState Nat key value world error} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (input : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem before oldEnd) ->
  (result : CanonicalReleaseReturn input) -> ReleaseOrder before (canonicalWord input result)
canonicalResultOrder input (actor ** result) = anchoredReleaseScript actor (computedWord result)

||| Run normalization again on the actual first result and its rebuilt
||| roster. Observations are stable, not the physical proof objects.
export
0 canonicalSecondPass : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} -> {roots : List (Nat, Component key value world error)} ->
  {initial : SystemState Nat key value world error} ->
  {before : List Nat} -> {oldEnd : SystemState Nat key value world error} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (input : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem before oldEnd) ->
  (first : CanonicalReleaseReturn input) -> (0 realFirst : normalizeCanonicalRelease input = Just first) ->
  (actor : Nat) -> (0 member : Elem actor before) -> (0 overlap : SourceOverlap ne source comp actor) ->
  (again : CanonicalReleaseReturn (returnedPresentation input first) **
    (normalizeCanonicalRelease (returnedPresentation input first) = Just again,
     fst first = fst again,
     canonicalWord input first = canonicalWord (returnedPresentation input first) again,
     canonicalSnapshots input first = canonicalSnapshots (returnedPresentation input first) again,
     SameExternalOrchestration ne (canonicalWhole input first) (canonicalWhole (returnedPresentation input first) again)))
canonicalSecondPass input first realFirst actor member overlap =
  case canonicalCallsAgree input (returnedPresentation input first)
    (\_, present => returnedOrderMember (canonicalResultOrder input first) present)
    (\_, present => originalOrderMember (canonicalResultOrder input first) present) actor member overlap of
      MkCanonicalAgreement recovered again computedFirst computedAgain same word snapshots external =>
        case justInjective (trans (sym computedFirst) realFirst) of
          Refl => (again ** (computedAgain, same, word, snapshots, external))
