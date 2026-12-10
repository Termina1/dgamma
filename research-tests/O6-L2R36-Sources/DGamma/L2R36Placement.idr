module DGamma.L2R36Placement

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35AppendedRootPlacement
import DGamma.L2R35ExtendedRootLife
import DGamma.L2R35LeafSuffix
import DGamma.L2R36SiblingCells
import DGamma.L2R36InputCursor
import DGamma.L2R36ChildSplice
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Construct the frozen placement record at the natural association.
||| Input agreement is the cursor's actual witness, not an assumed
||| final equality. The coverage field includes every supported child
||| of the specified supportState, which need not be the BA endpoint.
export
0 placeExtendedBA : {0 supportState, final : SystemState Nat Bool (\key => Unit) Unit String} ->
  {cut : SystemState Nat Bool (\key => Unit) Unit String} ->
  (0 original : Transitions (siblingState 0) supportState) ->
  (0 cells : SiblingFinishedCells supportState) ->
  (route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] cut) ->
  (life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] cut final) ->
  (cursor : ExactInputCursor (fst fixtureDictionaries) original
    (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace route))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))) ->
  CanonicalInputPlacement Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    supportState [0,3,4,5] original
    (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace route))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))
placeExtendedBA original cells route life cursor = MkCanonicalInputPlacement
  (exactCursorSharedInputs cursor)
  (\birth => fst (extendedBARootBirthFacts route life birth))
  (\birth => snd (extendedBARootBirthFacts route life birth))
  (\birth, site, isLife, owned => extendedBARootBeforeOwnLife route life birth site isLife owned)
  (allFinishedSiblingChildTimings cells (releaseRouteTrace route)
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))
