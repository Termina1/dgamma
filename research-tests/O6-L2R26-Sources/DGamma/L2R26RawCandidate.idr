module DGamma.L2R26RawCandidate

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6FrontNormal
import DGamma.L2R6Iteration
import DGamma.L2R6IterationObligations
import DGamma.L2R6Phase
import DGamma.L2R10OrdinalData
import DGamma.L2R10UniqueMoveDomain
import DGamma.L2R11WordInventory
import DGamma.L2R13TerminalMove
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorSegments
import DGamma.L2R16AnchorSquare
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorTrace
import DGamma.L2R16ProductionBridge
import DGamma.L2R18AnchorPassage
import DGamma.L2R18NativePassage
import DGamma.L2R19PhaseStructure
import DGamma.L2R19Root5Passage
import DGamma.L2R20Frontier
import DGamma.L2R23CandidateWord
import DGamma.L2R23ChainWord
import DGamma.L2R23SelectedPhase
import DGamma.L2R23SelectedMaximum
import DGamma.L2R24Lifetime
import DGamma.L2R24PhysicalRelease
import DGamma.L2R25AnchorInitialization
import DGamma.L2R26RawSource
import DGamma.L2R26RawUnique
import DGamma.L2R26WordBirth
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality
import Decidable.Equality.Core

%default total
%unbound_implicits off

||| Only a word shape: all statements below quantify over a separate
||| native realization. There is no asserted reached trace evaluator.
public export
rawAlternativeWord : List (Action Nat Bool (\key => Unit) Unit String)
rawAlternativeWord = [OInsert 0 Root (smallComponent False), OInsert 3 (ChildOf 0) (smallComponent False),
  OInsert 2 (ChildOf 0) (anchorComponent False), OInsert 1 (ChildOf 0) (anchorComponent True),
  LBegin 0, LAdvance 0, ORetire 1, ORemove 1, ORetire 2,
  OInsert 4 Root (anchorComponent True), ORemove 2, OInsert 5 Root (anchorComponent False), ORetire 3]

||| Derive necessarily selected word from exact old split, now on the real
||| empty-origin 13-edge source; no equality with any independently run state.
export
0 rawOldMoveDeterminesWord : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {run : Transitions (initializerState 0) last} ->
  {trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) run} ->
  (step : AdmittedDistanceMove Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) checkedWholeRawTrail trail) ->
  (0 atSelected : S (length (prefixWord step)) = 10) ->
  nativeActionWord trail = rawAlternativeWord
rawOldMoveDeterminesWord step atSelected = oldMoveWordReframed step
  [OInsert 0 Root (smallComponent False), OInsert 3 (ChildOf 0) (smallComponent False),
   OInsert 2 (ChildOf 0) (anchorComponent False), OInsert 1 (ChildOf 0) (anchorComponent True),
   LBegin 0, LAdvance 0, ORetire 1, ORemove 1, ORetire 2]
  [OInsert 5 Root (anchorComponent False), ORetire 3] (ORemove 2) (OInsert 4 Root (anchorComponent True))
  (cong pred atSelected) Refl

||| Native physical occurrence in every checked realization of a label word.
export
0 locateFromExactWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {run : Transitions initial final} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (labels : List (Action name key value world error)) -> (0 exact : nativeActionWord trail = labels) ->
  (slot : Nat) -> (label : Action name key value world error) ->
  (0 there : head' (drop slot labels) = Just label) ->
  (actual : LocatedActionOccurrence label run ** locatedActionOrdinal actual = slot)
locateFromExactWord {run} trail labels exact slot label there = locatePhysicalLabel slot run label
  (trans (nativeActionAtWord trail slot) (trans (cong (\word => head' (drop slot word)) exact) there))

||| An immutable child declaration from actual allocation to actual Remove.
public export
record RawBirthRelease (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (child, parent : name) (comp : Component key value world error)
  {initial, final : SystemState name key value world error} (run : Transitions initial final)
  (bornAt, releaseAt : Nat) where
  constructor MkRawBirthRelease
  rawBirthOccurrence : LocatedActionOccurrence (OInsert child (ChildOf parent) comp) run
  rawReleaseOccurrence : LocatedActionOccurrence (ORemove child) run
  0 rawBirthOrdinal : locatedActionOrdinal rawBirthOccurrence = bornAt
  0 rawReleaseOrdinal : locatedActionOrdinal rawReleaseOccurrence = releaseAt
  0 rawDeclarationAtRelease : declarationAt ne child (actionBeforeState rawReleaseOccurrence) = Just (ChildOf parent, comp)

||| Both physical occurrences are observed in the independently checked
||| whole run. The real prefix to Remove is then decoded through fresh birth
||| and immutable lifetime; only label equations are ever transported.
export
0 observeRawBirthRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {run : Transitions initial final} ->
  (ne : DecEq name) -> (child, parent : name) -> (comp : Component key value world error) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (labels : List (Action name key value world error)) -> (0 exact : nativeActionWord trail = labels) ->
  (before, afterLabels : List (Action name key value world error)) -> (releaseAt : Nat) ->
  (0 readsBirth : head' (drop (length before) labels) = Just (OInsert child (ChildOf parent) comp)) ->
  (0 readsRelease : head' (drop releaseAt labels) = Just (ORemove child)) ->
  (0 prefixShape : take releaseAt labels = before ++ OInsert child (ChildOf parent) comp :: afterLabels) ->
  (0 safe : All (\action => Either (Not (child = actionOwner action)) (action = ORetire child)) afterLabels) ->
  RawBirthRelease name key world error value ne child parent comp run (length before) releaseAt
observeRawBirthRelease {run} ne child parent comp trail labels exact before afterLabels releaseAt readsBirth readsRelease prefixShape safe =
  case locateFromExactWord trail labels exact (length before) (OInsert child (ChildOf parent) comp) readsBirth of
    (birth ** birthSlot) => case locateFromExactWord trail labels exact releaseAt (ORemove child) readsRelease of
      (release ** releaseSlot) => MkRawBirthRelease birth release birthSlot releaseSlot
        (declarationFromWordBirth ne child (ChildOf parent) comp before afterLabels (readExactChain (beforeActionOccurrence release))
          (trans (physicalPrefixLabels release)
            (trans (cong (\slot => take slot (chainWord run)) releaseSlot)
              (trans (cong (take releaseAt) (trans (sym (trailChainWord trail)) exact)) prefixShape))) safe)

||| First attained raw release: Child1 was actually born at 3 and still
||| has parent0 and its [True] declaration at physical Remove1 at 7.
export
0 candidateChild1BirthRelease : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {run : Transitions (initializerState 0) last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) run) ->
  (0 labels : nativeActionWord trail = rawAlternativeWord) ->
  RawBirthRelease Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) 1 0 (anchorComponent True) run 3 7
candidateChild1BirthRelease trail labels = observeRawBirthRelease (fst fixtureDictionaries) 1 0 (anchorComponent True)
  trail rawAlternativeWord labels
  [OInsert 0 Root (smallComponent False), OInsert 3 (ChildOf 0) (smallComponent False), OInsert 2 (ChildOf 0) (anchorComponent False)]
  [LBegin 0, LAdvance 0, ORetire 1] 7 Refl Refl Refl [Left apart, Left apart, Right Refl]
  where
    0 apart : Not (the Nat 1 = 0)
    apart Refl impossible

||| Second attained raw release: Child2 actually allocated at 2; its
||| immutable parent0 and [False] survive to the independent Remove2 at 10.
export
0 candidateChild2BirthRelease : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {run : Transitions (initializerState 0) last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) run) ->
  (0 labels : nativeActionWord trail = rawAlternativeWord) ->
  RawBirthRelease Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) 2 0 (anchorComponent False) run 2 10
candidateChild2BirthRelease trail labels = observeRawBirthRelease (fst fixtureDictionaries) 2 0 (anchorComponent False)
  trail rawAlternativeWord labels [OInsert 0 Root (smallComponent False), OInsert 3 (ChildOf 0) (smallComponent False)]
  [OInsert 1 (ChildOf 0) (anchorComponent True), LBegin 0, LAdvance 0, ORetire 1, ORemove 1, ORetire 2,
    OInsert 4 Root (anchorComponent True)] 10 Refl Refl Refl [Left apartOne, Left apartZero, Left apartZero,
    Left apartOne, Left apartOne, Right Refl, Left apartFour]
  where
    0 apartZero : Not (the Nat 2 = 0)
    apartZero Refl impossible
    0 apartOne : Not (the Nat 2 = 1)
    apartOne Refl impossible
    0 apartFour : Not (the Nat 2 = 4)
    apartFour Refl impossible

||| Read the actual root catalog in every independent realization.
export
0 candidateRawCatalog : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {run : Transitions (initializerState 0) last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) run) ->
  (0 labels : nativeActionWord trail = rawAlternativeWord) ->
  scanRootCatalog 0 trail = [MkRootCatalogEntry 0 0 (smallComponent False), MkRootCatalogEntry 9 4 (anchorComponent True),
    MkRootCatalogEntry 11 5 (anchorComponent False)]
candidateRawCatalog trail labels = trans (catalogFromNativeLabels 0 trail) (trans (cong (labelCatalog 0) labels) Refl)

||| Produce a hit at the same attained physical release, against the
||| child's own component. The child's actual source declaration owns it.
export
0 rawBirthReleaseHit : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (child, parent : name) -> (comp : Component key value world error) ->
  {initial, final : SystemState name key value world error} -> {run : Transitions initial final} -> {born, released : Nat} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (packet : RawBirthRelease name key world error value ne child parent comp run born released) ->
  (0 shares : childDeclaredOverlap ke comp (ChildOf parent) comp = True) -> Elem released (scanReleaseOrdinals ne ke comp 0 (released + 1) trail)
rawBirthReleaseHit ne ke child parent comp trail packet shares =
  replace {p = \n => Elem n (scanReleaseOrdinals ne ke comp 0 (n + 1) trail)} (rawReleaseOrdinal packet)
    (locatedReleaseScanMember ne ke comp trail (ORemove child) (rawReleaseOccurrence packet) 0
      (releaseFromDeclarationView ne ke comp comp child parent (actionBeforeState (rawReleaseOccurrence packet))
        (rawDeclarationAtRelease packet) shares))

||| The actual scanner hit at the displaced Remove2 attains Root5's true
||| maximum (11 exclusive). Each of the three real catalog scans is bounded
||| by its own physical root cut, including the added Root0 entry.
export
0 rawRoot5AttainedAnchor : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {run : Transitions (initializerState 0) last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) run) ->
  (0 labels : nativeActionWord trail = rawAlternativeWord) ->
  (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) trail 11 = Just 11,
   Elem (MkRootCatalogEntry 11 5 (anchorComponent False)) (scanRootCatalog 0 trail),
   ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) trail 11)
rawRoot5AttainedAnchor trail labels =
  (trans (cong (\entries => lastReleaseCut (concatMap (\entry => scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries)
      (catalogComponent entry) 0 (catalogOrdinal entry) trail) (filter (\entry => catalogOrdinal entry <= 11) entries))) catalog)
    (attainedReleaseMaximum 10 ((initialOnly ++ earlier) ++ laterOnly) bounded (addRight (initialOnly ++ earlier) hit)),
   replace {p = Elem (MkRootCatalogEntry 11 5 (anchorComponent False))} (sym catalog) (There (There Here)),
   KeyForces {ordinal = 11} (replace {p = Elem 11} (sym (cong (map catalogOrdinal) catalog)) (There (There Here)))
     (rewrite catalog in rewrite nonempty laterOnly hit in Refl))
  where
    0 catalog : scanRootCatalog 0 trail = [MkRootCatalogEntry 0 0 (smallComponent False), MkRootCatalogEntry 9 4 (anchorComponent True),
      MkRootCatalogEntry 11 5 (anchorComponent False)]
    catalog = candidateRawCatalog trail labels
    0 initialOnly : List Nat
    initialOnly = scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (smallComponent False) 0 0 trail
    0 earlier : List Nat
    earlier = scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent True) 0 9 trail
    0 laterOnly : List Nat
    laterOnly = scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 0 11 trail
    0 hit : Elem 10 laterOnly
    hit = rawBirthReleaseHit (fst fixtureDictionaries) (snd fixtureDictionaries) 2 0 (anchorComponent False) trail
      (candidateChild2BirthRelease trail labels) Refl
    0 nonempty : (items : List Nat) -> (0 item : Elem 10 items) -> not (null items) = True
    nonempty [] item = absurd item
    nonempty (_ :: _) item = Refl
    0 addRight : (prefixItems : List Nat) -> (0 which : Elem 10 laterOnly) -> Elem 10 (prefixItems ++ laterOnly)
    addRight [] which = which
    addRight (_ :: rest) which = There (addRight rest which)
    0 splitMembership : (n : Nat) -> (l, r : List Nat) -> (0 whereIn : Elem n (l ++ r)) -> Either (Elem n l) (Elem n r)
    splitMembership n [] r whereIn = Right whereIn
    splitMembership _ (_ :: _) r Here = Left Here
    splitMembership n (h :: t) r (There later) = case splitMembership n t r later of
      Left first => Left (There first)
      Right rightMember => Right rightMember
    0 boundEarlier : (n : Nat) -> (0 whereIn : Elem n (initialOnly ++ earlier)) -> LTE n 10
    boundEarlier n whereIn = case splitMembership n initialOnly earlier whereIn of
      Left zero => absurd (releaseMemberStrictlyBefore (fst fixtureDictionaries) (snd fixtureDictionaries) (smallComponent False) 0 0 trail n zero)
      Right first => lteSuccRight (lteSuccLeft (releaseMemberStrictlyBefore (fst fixtureDictionaries) (snd fixtureDictionaries)
        (anchorComponent True) 0 9 trail n first))
    0 underTen : {n : Nat} -> (0 earlier : LT n 11) -> LTE n 10
    underTen (LTESucc enough) = enough
    0 bounded : (n : Nat) -> (0 whereIn : Elem n ((initialOnly ++ earlier) ++ laterOnly)) -> LTE n 10
    bounded n whereIn = case splitMembership n (initialOnly ++ earlier) laterOnly whereIn of
      Left first => boundEarlier n first
      Right rightMember => underTen (releaseMemberStrictlyBefore (fst fixtureDictionaries) (snd fixtureDictionaries)
        (anchorComponent False) 0 11 trail n rightMember)

||| The independently checked candidate cannot provide Root5's structural
||| phase: exact native release at 10 and actual Root4 at 9 split its core.
export
0 rawCandidateRoot5Obstruction : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {run : Transitions (initializerState 0) last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) run) ->
  (0 labels : nativeActionWord trail = rawAlternativeWord) ->
  (Elem (MkRootCatalogEntry 11 5 (anchorComponent False)) (scanRootCatalog 0 trail),
   ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) trail 11,
   Not (ForcedRootPhase Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
     trail (MkRootCatalogEntry 11 5 (anchorComponent False))))
rawCandidateRoot5Obstruction trail labels = case rawRoot5AttainedAnchor trail labels of
  (anchor, member, forced) => (member, forced, \phase => phasePenultimateRootContradiction phase
    9 4 (anchorComponent True) anchor (trans (nativeActionAtWord trail 9) (trans (cong (\word => head' (drop 9 word)) labels) Refl)))

||| The exact old selected-move existence type is false even with a common
||| empty origin and unique births, on this PROVABLY UNDISCIPLINED raw source.
||| No statement about licensed executions, the paper or production follows.
export
0 rawFromEmptyDeniesOldUniqueMove : Not (GeneralAdmittedMoveExistenceUnique (fst fixtureDictionaries) (snd fixtureDictionaries) checkedWholeRawTrail)
rawFromEmptyDeniesOldUniqueMove producer =
  case producer checkedRawUniqueBirths rawOriginValid (MkFrontNormal True (cong fst rawSourceBits) Refl)
    (MkForcedRootNeverRetired True (cong snd rawSourceBits) Refl)
    (\entry, member, forced => rawOriginPhases entry member forced)
    (MkRootCatalogEntry 10 4 (anchorComponent True)) (fst rawSelectedRoot4) (fst (snd rawSelectedRoot4))
    (\entry, member, earlier, forced => rawEarlierPlaced entry member earlier forced)
    (replace {p = LT 0} (sym (snd (snd rawSelectedRoot4))) (LTESucc LTEZero)) of
    (nextFinal ** nextRun ** nextTrail ** step ** (selected, atSelected, front, never, phases)) =>
      case rawCandidateRoot5Obstruction nextTrail (rawOldMoveDeterminesWord step atSelected) of
        (member, forced, noPhase) => noPhase (phases (MkRootCatalogEntry 11 5 (anchorComponent False)) member forced)
