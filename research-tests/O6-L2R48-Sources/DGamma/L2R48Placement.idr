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
