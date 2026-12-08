module DGamma.L2R30LicensedBraid

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R5Extensional
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R28InternalSchedules
import DGamma.L2R28InternalLicense
import DGamma.L2R29LinkedSiblingRun
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30ReleaseBraid
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| This is the actual R28 False suffix, not an independently authored
||| target. Its canonical Remove equations are the two checked source edges.
public export
0 licensedABRoute : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
  (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (controlScheduleState False 1))
  [1,2] [(4, anchorComponent True), (5, anchorComponent False)] (controlScheduleState False 5)
licensedABRoute = ReleaseStep 1 Refl (ReleaseStep 2 Refl (ReleasesDone
  (RootStep 4 (anchorComponent True) Refl (RootStep 5 (anchorComponent False) Refl RootsDone))))

public export
0 licensedALeaf : ReadyLeaf Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) 0 1
    (registry (controlScheduleState False 1))
licensedALeaf = MkReadyLeaf (retireFiber (freshFiber (anchorComponent True) (ChildOf 0))) Refl Refl Refl Refl Refl

public export
0 licensedBRoster : LeafRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
  (fst fixtureDictionaries) 0 (registry (controlScheduleState False 1)) [2]
licensedBRoster = LeafRosterMore
  (MkReadyLeaf (retireFiber (freshFiber (anchorComponent False) (ChildOf 0))) Refl Refl Refl Refl Refl)
  absent LeafRosterEnd
  where
    0 absent : Not (Elem (the Nat 2) [])
    absent Here impossible
    absent (There _) impossible
