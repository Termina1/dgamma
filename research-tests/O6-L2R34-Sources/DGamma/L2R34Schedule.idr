module DGamma.L2R34Schedule

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34License
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30ReleaseBraid
import DGamma.L2R34Release
import DGamma.L2R30RouteWords
import DGamma.L2R5Extensional
import DGamma.CP4RuntimeBindings
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Roster is read at the reached cut after both Retires. The neutral child
||| is not a removal candidate, and remains in the source registry.
export
0 siblingRoster :
  (ReadyLeaf Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) 0 1 (registry (siblingState 10)),
   LeafRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
     (fst fixtureDictionaries) 0 (registry (siblingState 10)) [2])
siblingRoster =
  (MkReadyLeaf (retireFiber (freshFiber (anchorComponent True) (ChildOf 0))) Refl Refl Refl Refl Refl,
   LeafRosterMore (MkReadyLeaf (retireFiber (freshFiber (anchorComponent False) (ChildOf 0))) Refl Refl Refl Refl Refl)
     uninhabited LeafRosterEnd)

||| Run the parametric A-last scheduler once at the authentic source. The
||| endpoint and native suffix are returned, never provided as hypotheses.
export
0 deferredSibling : (destination : SystemState Nat Bool (\k => Unit) Unit String **
  after : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] destination **
  ReleaseBraid {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) 1
    (appendTransitions siblingPrefix (releaseRouteTrace siblingOriginalRoute))
    (appendTransitions siblingPrefix (releaseRouteTrace after)))
deferredSibling = case deferRelease (fst fixtureDictionaries) (snd fixtureDictionaries) 0 ()
  (registry (siblingState 10)) 1 [2] siblingOriginalRoute (fst siblingRoster) (snd siblingRoster) distinct
  (checkedTransitionTargetValid (siblingEdge 9)) of
    (destination ** route ** braid) => (destination ** route ** braidWithNativePrefix siblingPrefix braid)
  where
    0 distinct : Not (Elem (the Nat 1) [2])
    distinct Here impossible
    distinct (There none) = absurd none
