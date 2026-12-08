module DGamma.L2R24IndependentCandidate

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
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R2SmallStates
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6FrontNormal
import DGamma.L2R6Iteration
import DGamma.L2R6IterationObligations
import DGamma.L2R6Phase
import DGamma.L2R8NativeWords
import DGamma.L2R10OrdinalData
import DGamma.L2R10UniqueMoveDomain
import DGamma.L2R11ClassifierSquare
import DGamma.L2R13TerminalMove
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorSegments
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorTrace
import DGamma.L2R18AnchorPassage
import DGamma.L2R18NativePassage
import DGamma.L2R19IndexedCore
import DGamma.L2R19PhaseStructure
import DGamma.L2R19Root5Passage
import DGamma.L2R20Frontier
import DGamma.L2R23CandidateWord
import DGamma.L2R23ChainWord
import DGamma.L2R23SelectedPhase
import DGamma.L2R23SelectedMaximum
import DGamma.L2R24Lifetime
import DGamma.L2R24PhysicalRelease
import DGamma.L2R24SourcePremises
import Data.Bool
import Data.DPair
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

||| The complete target label word follows from the actual old move and its
||| selected cut, never from a supposedly shared native prefix.
export
0 oldFrontierTargetWord : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {run : Transitions (anchorState 0) last} ->
  {trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) run} ->
  (step : AdmittedDistanceMove Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (snd root5Advanced) trail) ->
  (0 atSelected : S (length (prefixWord step)) = 6) ->
  nativeActionWord trail = [LBegin 0, LAdvance 0, ORetire 1, ORemove 1, ORetire 2,
    OInsert 4 Root (anchorComponent True), ORemove 2, OInsert 5 Root (anchorComponent False), ORetire 3]
oldFrontierTargetWord step atSelected = oldMoveWordReframed step
  [LBegin 0, LAdvance 0, ORetire 1, ORemove 1, ORetire 2]
  [OInsert 5 Root (anchorComponent False), ORetire 3] (ORemove 2) (OInsert 4 Root (anchorComponent True))
  (cong pred atSelected) Refl

||| In every checked realization the actual Remove2 head is at physical 6.
export
0 independentRemove2At : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {run : Transitions (anchorState 0) last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) run) ->
  (0 labels : nativeActionWord trail = [LBegin 0, LAdvance 0, ORetire 1, ORemove 1, ORetire 2,
    OInsert 4 Root (anchorComponent True), ORemove 2, OInsert 5 Root (anchorComponent False), ORetire 3]) ->
  (loc : LocatedActionOccurrence (ORemove 2) run ** locatedActionOrdinal loc = 6)
independentRemove2At {run} trail labels = locatePhysicalLabel 6 run (ORemove 2)
  (trans (nativeActionAtWord trail 6) (trans (cong (\word => head' (drop 6 word)) labels) Refl))

||| The six physical actions before Remove2 contain only its own Retire
||| and five foreign actions; no removal/rebirth or preset final fiber.
export
0 independentPrefixKeepsChild2 : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {run : Transitions (anchorState 0) last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) run) ->
  (0 labels : nativeActionWord trail = [LBegin 0, LAdvance 0, ORetire 1, ORemove 1, ORetire 2,
    OInsert 4 Root (anchorComponent True), ORemove 2, OInsert 5 Root (anchorComponent False), ORetire 3]) ->
  (loc : LocatedActionOccurrence (ORemove 2) run) -> (0 atSix : locatedActionOrdinal loc = 6) ->
  All (\action => Either (Not (2 = actionOwner action)) (action = ORetire 2)) (chainWord (beforeActionOccurrence loc))
independentPrefixKeepsChild2 {run} trail labels loc atSix =
  replace {p = All (\action => Either (Not (2 = actionOwner action)) (action = ORetire 2))}
    (sym (trans (physicalPrefixLabels loc)
      (trans (cong (\slot => take slot (chainWord run)) atSix)
        (trans (cong (take 6) (trans (sym (trailChainWord trail)) labels)) Refl))))
    [Left (\eq => uninhabited eq), Left (\eq => uninhabited eq), Left (\eq => uninhabited eq),
     Left (\eq => uninhabited eq), Right Refl, Left (\eq => uninhabited eq)]

||| At the common initial state Child2 really is declared as ChildOf 0
||| with provision [False]; this is an observation, not a birth assumption.
export
0 initialChild2Declaration : declarationAt (fst fixtureDictionaries) 2 (anchorState 0) = Just (ChildOf 0, anchorComponent False)
initialChild2Declaration = Refl

||| The immutable declaration is read at the independent candidate's
||| actual Remove2 source. The root and child really share [False].
export
0 independentChild2ReleaseGuard : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {run : Transitions (anchorState 0) last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) run) ->
  (0 labels : nativeActionWord trail = [LBegin 0, LAdvance 0, ORetire 1, ORemove 1, ORetire 2,
    OInsert 4 Root (anchorComponent True), ORemove 2, OInsert 5 Root (anchorComponent False), ORetire 3]) ->
  (loc : LocatedActionOccurrence (ORemove 2) run) -> (0 atSix : locatedActionOrdinal loc = 6) ->
  ownChildReleaseStep (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) (actionBeforeState loc) (ORemove 2) = True
independentChild2ReleaseGuard trail labels loc atSix = releaseFromDeclarationView (fst fixtureDictionaries) (snd fixtureDictionaries)
  (anchorComponent False) (anchorComponent False) 2 0 (actionBeforeState loc)
  (trans (retireForeignPrefixRetainsDeclaration (fst fixtureDictionaries) 2 (beforeActionOccurrence loc)
    (independentPrefixKeepsChild2 trail labels loc atSix)) initialChild2Declaration) Refl

||| The new observation is one real hit at 6, not an equality of scanners,
||| full ordered dictionaries, initial lookup proofs, or final states.
export
0 independentWordReleaseHit : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {run : Transitions (anchorState 0) last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) run) ->
  (0 labels : nativeActionWord trail = [LBegin 0, LAdvance 0, ORetire 1, ORemove 1, ORetire 2,
    OInsert 4 Root (anchorComponent True), ORemove 2, OInsert 5 Root (anchorComponent False), ORetire 3]) ->
  Elem 6 (scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 0 7 trail)
independentWordReleaseHit trail labels = case independentRemove2At trail labels of
  (loc ** atSix) => replace {p = \n => Elem n (scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries)
       (anchorComponent False) 0 (n + 1) trail)} atSix
    (locatedReleaseScanMember (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) trail
       (ORemove 2) loc 0 (independentChild2ReleaseGuard trail labels loc atSix))

||| For every realization of the alternate word, Root5 is a genuine forced
||| birth at 7 and has no structural phase. The actual hit at 6 bounds and
||| attains its maximum; Root4's distinct birth at 5 breaks its owned core.
export
0 independentRoot5Obstruction : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {run : Transitions (anchorState 0) last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) run) ->
  (0 labels : nativeActionWord trail = [LBegin 0, LAdvance 0, ORetire 1, ORemove 1, ORetire 2,
    OInsert 4 Root (anchorComponent True), ORemove 2, OInsert 5 Root (anchorComponent False), ORetire 3]) ->
  (Elem (MkRootCatalogEntry 7 5 (anchorComponent False)) (scanRootCatalog 0 trail),
   ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) trail 7,
   Not (ForcedRootPhase Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      trail (MkRootCatalogEntry 7 5 (anchorComponent False))))
independentRoot5Obstruction trail labels =
  case root5AnchorFromMaximalHit trail
    (trans (catalogFromNativeLabels 0 trail) (trans (cong (labelCatalog 0) labels) Refl))
    (independentWordReleaseHit trail labels) of
    (anchor, member, forced) => (member, forced, \phase => phasePenultimateRootContradiction phase
      5 4 (anchorComponent True) anchor (trans (nativeActionAtWord trail 5)
        (trans (cong (\word => head' (drop 5 word)) labels) Refl)))

||| Negation of the exact old L2R10 lane obligation, on its stated domain
||| (including a valid, nonempty initial registry). This is not a paper or
||| frozen production counterexample. Every antecedent is a checked input.
export
0 frontierDeniesOldUniqueMove : Not (GeneralAdmittedMoveExistenceUnique (fst fixtureDictionaries) (snd fixtureDictionaries) (snd root5Advanced))
frontierDeniesOldUniqueMove producer =
  case producer frontierUnique frontierInitialValid frontierFront frontierNeverRetired
    (\entry, member, forced => frontierAllPhases entry member forced)
    (MkRootCatalogEntry 6 4 (anchorComponent True)) frontierRoot4Member frontierRoot4Forced
    (\entry, member, earlier, forced => frontierEarlierPlaced entry member earlier forced) frontierRoot4Positive of
    (nextFinal ** nextRun ** nextTrail ** step ** (selected, atSelected, front, never, phases)) =>
      case independentRoot5Obstruction nextTrail (oldFrontierTargetWord step atSelected) of
        (member, forced, noPhase) => noPhase (phases (MkRootCatalogEntry 7 5 (anchorComponent False)) member forced)
