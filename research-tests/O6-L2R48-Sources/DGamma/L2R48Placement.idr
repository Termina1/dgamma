module DGamma.L2R48Placement

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.Nat
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R35AppendedRootPlacement
import DGamma.L2R35ExtendedRootLife
import DGamma.L2R36ChildSplice
import DGamma.L2R36SiblingCells
import DGamma.L2R38AppendRootTiming
import DGamma.L2R38AppendChildTiming
import DGamma.L2R38Root4Frame
import DGamma.L2R38Root45Cells
import DGamma.L2R38OriginalChildBack
import DGamma.L2R48Inputs

%default total
%unbound_implicits off


||| Produce the production placement from route-owned births and checked
||| Child3 life, consuming actual input alignment, not an exact cursor.
export
0 placeAtChildBoundary : {0 supportState, final : SystemState Nat Bool (\key => Unit) Unit String} ->
  {cut : SystemState Nat Bool (\key => Unit) Unit String} ->
  (0 original : Transitions (siblingState 0) supportState) ->
  (0 cells : SiblingFinishedCells supportState) ->
  (run : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] cut) ->
  (life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] cut final) ->
  (0 literal : SameExternalOrchestration (fst fixtureDictionaries) original
    (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace run)) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))) ->
  CanonicalInputPlacement Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) supportState [0,3,4,5] original
    (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace run)) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))
placeAtChildBoundary original cells run life literal = MkCanonicalInputPlacement literal
  (\birth => fst (extendedBARootBirthFacts run life birth))
  (\birth => snd (extendedBARootBirthFacts run life birth))
  (\birth, occurrence, active, owner => extendedBARootBeforeOwnLife run life birth occurrence active owner)
  (allFinishedSiblingChildTimings cells (releaseRouteTrace run) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))


||| Lift placement across a pair of independently checked lifecycle
||| spines. Pull a final ChildOf lookup back along the original spine;
||| the returned spine transports its actual located birth and timing.
export
0 placeAcrossCheckedLeaf : {0 aCut, bCut, aEnd, bEnd : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> {0 actor : Nat} -> {0 order : List Nat} ->
  (past : Transitions (siblingState 0) bCut) ->
  (0 before : CanonicalInputPlacement Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) aCut order original past) ->
  (left : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [actor] aCut aEnd) ->
  (right : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [actor] bCut bEnd) ->
  (0 childBack : (n, parent : Nat) -> (fiber : Fiber Nat Bool (\k => Unit) Unit String) ->
    lookupFiber {name = Nat} {key = Bool} {value = \k => Unit} {world = Unit} {error = String}
      @{fst fixtureDictionaries} n (registry aEnd) = Just fiber ->
    fiberParent fiber = ChildOf parent ->
    lookupFiber {name = Nat} {key = Bool} {value = \k => Unit} {world = Unit} {error = String}
      @{fst fixtureDictionaries} n (registry aCut) = Just fiber) ->
  CanonicalInputPlacement Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) aEnd order
    (appendTransitions original (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) left)) (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) right))
placeAcrossCheckedLeaf past before left right childBack = MkCanonicalInputPlacement
  (appendCheckedLifeInputs (fst fixtureDictionaries) (snd fixtureDictionaries) (placementExternalInputsSame before) left right)
  (\birth => fst (rootBirthAfterLeaf past before right birth))
  (\birth => snd (rootBirthAfterLeaf past before right birth))
  (\birth, site, isLife, owner => rootBeforeLifeAfterLeaf past before right birth site isLife owner)
  (\n, parent, member, fiber, found, declared => appendSurvivingChildTiming past
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) right)
    (childGenerationBeforeOwnLifecycle before n parent member fiber (childBack n parent fiber found declared) declared))


||| For two native root-only extensions, derive both backward child
||| frames from the original's own checked Finish cell observations.
export
0 placeAcrossRoot45 : {0 aCut, bCut, aFour, bFour, aEnd, bEnd : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} ->
  (past : Transitions (siblingState 0) bCut) ->
  (0 before : CanonicalInputPlacement Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) aCut [0,3,4,5] original past) ->
  (a4 : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] aCut aFour) -> (b4 : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] bCut bFour) ->
  (a5 : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5] aFour aEnd) -> (b5 : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5] bFour bEnd) ->
  (0 originalFour : Root4Frame aCut aFour) -> (0 originalFive : Root45Cells aEnd) ->
  CanonicalInputPlacement Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) aEnd [0,3,4,5]
    (appendTransitions (appendTransitions original (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) a4)) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) a5))
    (appendTransitions (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) b4)) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) b5))
placeAcrossRoot45 past before a4 b4 a5 b5 originalFour originalFive =
  placeAcrossCheckedLeaf (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) b4))
    (placeAcrossCheckedLeaf past before a4 b4
      (\n, parent, fiber, found, declared => originalChildBackAcrossRoot 4 a4
        (setFiberLifecycle (freshFiber (anchorComponent True) Root) (Active id EmptyView)) Refl
        (root4CheckedActive originalFour) n parent fiber found declared)) a5 b5
    (\n, parent, fiber, found, declared => originalChildBackAcrossRoot 5 a5
      (setFiberLifecycle (freshFiber (anchorComponent False) Root) (Active id EmptyView)) Refl
      (activeRoot5 originalFive) n parent fiber found declared)
