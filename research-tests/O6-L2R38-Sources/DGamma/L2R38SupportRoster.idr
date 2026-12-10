module DGamma.L2R38SupportRoster

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35EdgeFactory
import DGamma.L2R35OriginalSupport
import DGamma.L2R36SupportAtCell
import DGamma.L2R38ExtendedSupport
import DGamma.L2R38Root45Cells
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Supply one checked support observation to a physical roster query.
||| The Child3 branch checks support of its own parent in the same cut.
export
0 supportAtRoot45Member : (end : SystemState Nat Bool (\key => Unit) Unit String) ->
  (0 cells : Root45Cells end) -> (n : Nat) -> (0 at : Elem n [0,3,4,5]) ->
  isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} n end = True
supportAtRoot45Member end cells _ Here = computedSupportAtCell (fst fixtureDictionaries) (snd fixtureDictionaries) 0 end
  (siblingFrame 3) Root (otherAfter45 cells 0 not03 not04 not05) Refl Refl Refl
  where
    0 not03 : Not (the Nat 0 = 3)
    not03 Refl impossible
    0 not04 : Not (the Nat 0 = 4)
    not04 Refl impossible
    0 not05 : Not (the Nat 0 = 5)
    not05 Refl impossible
supportAtRoot45Member end cells _ (There Here) = trans
  (computedSupportAtCell (fst fixtureDictionaries) (snd fixtureDictionaries) 3 end
    (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView))
    (ChildOf 0) (activeChild3 cells) Refl Refl Refl)
  parentHere
  where
    0 not03 : Not (the Nat 0 = 3)
    not03 Refl impossible
    0 not04 : Not (the Nat 0 = 4)
    not04 Refl impossible
    0 not05 : Not (the Nat 0 = 5)
    not05 Refl impossible
    0 parentHere : isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} 0 end = True
    parentHere = computedSupportAtCell (fst fixtureDictionaries) (snd fixtureDictionaries) 0 end
      (siblingFrame 3) Root (otherAfter45 cells 0 not03 not04 not05) Refl Refl Refl
supportAtRoot45Member end cells _ (There (There Here)) = computedSupportAtCell (fst fixtureDictionaries) (snd fixtureDictionaries) 4 end
  (setFiberLifecycle (freshFiber (anchorComponent True) Root) (Active id EmptyView)) Root (activeRoot4 cells) Refl Refl Refl
supportAtRoot45Member end cells _ (There (There (There Here))) = computedSupportAtCell (fst fixtureDictionaries) (snd fixtureDictionaries) 5 end
  (setFiberLifecycle (freshFiber (anchorComponent False) Root) (Active id EmptyView)) Root (activeRoot5 cells) Refl Refl Refl
supportAtRoot45Member end cells _ (There (There (There (There noMember)))) = absurd noMember
