module DGamma.L2R35ReachedRootCuts

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R32ScheduledEarliest
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Schedule
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Freshness and all-earlier-cut rejection at the native post-Remove
||| root segment, based on the actual last routed True-provision release.
||| This consumes the BA route and not a proposed endpoint or label word.
export
0 siblingEarliestRootTail : {final : SystemState Nat Bool (\key => Unit) Unit String} ->
  (run : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] final) ->
  EarliestOnNativeTail Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendTransitions siblingPrefix (releaseRouteTrace run)) 12
siblingEarliestRootTail run = earliestOnReachedReleaseRoute (fst fixtureDictionaries) (snd fixtureDictionaries)
  0 1 4 (anchorComponent True) () (registry (siblingState 10)) siblingPrefix [2]
  (fst siblingRoster) (snd siblingRoster) apart Refl True Here held run
  where
    0 apart : Not (Elem (the Nat 1) [2])
    apart Here impossible
    apart (There beyond) = absurd beyond
    0 held : Elem True (dependencies (componentProvisions (fiberComponent (leafFiber (fst siblingRoster)))))
    held = replace {p = \fiber => Elem True (dependencies (componentProvisions (fiberComponent fiber)))}
      (justInjective (trans (sym observed) (leafFound (fst siblingRoster)))) Here
      where
        0 observed : lookupFiber @{fst fixtureDictionaries} 1 (registry (siblingState 10)) =
          Just (retireFiber (freshFiber (anchorComponent True) (ChildOf 0)))
        observed = Refl
