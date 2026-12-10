module DGamma.L2R39RosterActivity

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R38Root45Cells
import DGamma.L2R38SupportRoster
import DGamma.L2R39CellReadback
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Membership selects among actual readbacks, not a purported inference
||| of activity from membership. The third child uses its ChildOf 0 cell.
export
0 root45RosterActivity : (0 end : SystemState Nat Bool (\key => Unit) Unit String) ->
  (0 cells : Root45Cells end) -> (n : Nat) -> (0 member : Elem n [0,3,4,5]) ->
  (supportedActiveAt @{fst fixtureDictionaries} n end = True, installedAt @{fst fixtureDictionaries} n end = True)
root45RosterActivity end cells _ Here = activeInstalledAtFromCell (fst fixtureDictionaries) 0 end (siblingFrame 3)
  (otherAfter45 cells 0 not03 not04 not05) Refl
  where
    0 not03 : Not (the Nat 0 = 3)
    not03 Refl impossible
    0 not04 : Not (the Nat 0 = 4)
    not04 Refl impossible
    0 not05 : Not (the Nat 0 = 5)
    not05 Refl impossible
root45RosterActivity end cells _ (There Here) = activeInstalledAtFromCell (fst fixtureDictionaries) 3 end
  (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView)) (activeChild3 cells) Refl
root45RosterActivity end cells _ (There (There Here)) = activeInstalledAtFromCell (fst fixtureDictionaries) 4 end
  (setFiberLifecycle (freshFiber (anchorComponent True) Root) (Active id EmptyView)) (activeRoot4 cells) Refl
root45RosterActivity end cells _ (There (There (There Here))) = activeInstalledAtFromCell (fst fixtureDictionaries) 5 end
  (setFiberLifecycle (freshFiber (anchorComponent False) Root) (Active id EmptyView)) (activeRoot5 cells) Refl
root45RosterActivity end cells _ (There (There (There (There beyond)))) = absurd beyond
