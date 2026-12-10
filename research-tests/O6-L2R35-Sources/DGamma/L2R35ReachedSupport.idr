module DGamma.L2R35ReachedSupport

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R2RootPhase
import DGamma.L2R5Extensional
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30ReleaseBraid
import DGamma.L2R30RouteWords
import DGamma.L2R34Native
import DGamma.L2R34Support
import DGamma.L2R34Release
import DGamma.L2R34Schedule
import DGamma.L2R35EdgeFactory
import DGamma.L2R35OriginalSupport
import Data.DPair
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the scheduler braid's native endpoint observations to recover the
||| complete same constraint graph, with the original actual edge retained.
export
0 reachedSiblingOrders : {0 destination : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) (siblingState 14)} ->
  {0 reached : Transitions (siblingState 0) destination} ->
  (0 path : ReleaseBraid {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) 1 original reached) ->
  (LinearizesSupport Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) destination [0,3,4,5],
   SupportEdge (fst fixtureDictionaries) destination 0 3)
reachedSiblingOrders {destination} path =
  (orderFromSiblingSupport destination computedSupport invertActualEdge,
   supportEdgeAcrossLookups (extensionalLookup endpoint) originalSiblingActualEdge)
  where
    0 endpoint : RegistryExtensional Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
      (siblingState 14) destination
    endpoint = braidExtensional (fst fixtureDictionaries) path
    0 computedSupport : supportSet @{fst fixtureDictionaries} @{snd fixtureDictionaries} destination = [3,0,4,5]
    computedSupport = trans (sym (supportSetAcrossSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries)
      (siblingState 14) destination (braidSnapshot path))) siblingOriginalSupport
    0 invertActualEdge : {from, to : Nat} -> SupportEdge (fst fixtureDictionaries) destination from to -> (from = 0, to = 3)
    invertActualEdge edge = originalSiblingEdgeOnly (supportEdgeAcrossLookups (\n => sym (extensionalLookup endpoint n)) edge)
