module DGamma.L2R56RoutedPublishers

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R33NativeCoverage
import DGamma.L2R34Native
import DGamma.L2R47Route
import DGamma.L2R53NativePublisher
import DGamma.L2R53Publisher
import DGamma.L2R56LocatePublishers
import DGamma.L2R56PublisherWindows

%default total
%unbound_implicits off

||| Discharge the history premises by inspecting the real sibling prefix
||| and the actual routed release/insert edges, without reading its word.
export
0 publisherWindowsOnRoute : {0 word : List Nat} ->
  {0 start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10)) word
    [(4, publishingRoot True), (5, publishingRoot False)] start) ->
  (firstLife : PublishedRootLife 5 False start) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  AdjacentPublisherWindows (appendTransitions siblingPrefix (releaseRouteTrace route)) firstLife secondLife
publisherWindowsOnRoute route firstLife secondLife = locateAdjacentPublishers
  (appendTransitions siblingPrefix (releaseRouteTrace route)) firstLife secondLife
  (noOutsideActorLife (noActorInOnly fiveNotParent) coverage)
  (noOutsideActorLife (noActorInOnly fourNotParent) coverage)
  where
    0 coverage : LifecycleActorsCovered [the Nat 0]
      (appendTransitions siblingPrefix (releaseRouteTrace route))
    coverage = coverRoutedPrefix Here route

    0 fiveNotParent : Not (the Nat 5 = 0)
    fiveNotParent Refl impossible

    0 fourNotParent : Not (the Nat 4 = 0)
    fourNotParent Refl impossible
