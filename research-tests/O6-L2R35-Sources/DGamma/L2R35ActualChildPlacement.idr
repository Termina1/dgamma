module DGamma.L2R35ActualChildPlacement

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
import DGamma.L2R35LeafSuffix
import DGamma.L2R35ActualNeutral
import DGamma.L2R35ChildPlacement
import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| On the actual deferred BA run including its not-vacuous checked Child3
||| lifecycle, produce the original fresh physical birth and its strict
||| order against every located own lifecycle occurrence of that run.
export
0 actualDeferredChildPlacement : (cut : SystemState Nat Bool (\key => Unit) Unit String **
  route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] cut **
  final : SystemState Nat Bool (\key => Unit) Unit String **
  life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] cut final **
  component : Component Bool (\key => Unit) Unit String **
  birth : LocatedGeneratedRegistration 3 0 component
    (appendTransitions siblingPrefix (appendTransitions (releaseRouteTrace route)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))) **
  (lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
      @{fst fixtureDictionaries} 3 (registry (registrationBefore birth)) = Nothing,
   (action : Action Nat Bool (\key => Unit) Unit String) ->
   (physical : LocatedActionOccurrence action
     (appendTransitions siblingPrefix (appendTransitions (releaseRouteTrace route)
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)))) ->
   isLifecycleAction action = True -> actionOwner action = 3 ->
   LT (registrationOrdinal birth) (locatedActionOrdinal physical)))
actualDeferredChildPlacement = case actualDeferredNeutral of
  (cut ** route ** (braid, MkEmptyLeafReplay final life snapshot)) =>
    (cut ** route ** final ** life ** neutralChildPlacementBody
      (appendTransitions (releaseRouteTrace route) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)))
