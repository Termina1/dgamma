module DGamma.L2R41Root45Health

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R38Root45Cells
import DGamma.L2R41RegistryHealth
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exact component, parent, retirement flag, table and active EmptyView
||| of any registry entry at an extended endpoint. The only possible
||| names are the four constructor indices.
public export
data Root45LiveCell : Nat -> Fiber Nat Bool (\key => Unit) Unit String -> Type where
  Host0 : Root45LiveCell 0 (siblingFrame 3)
  Child3 : Root45LiveCell 3 (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView))
  Root4 : Root45LiveCell 4 (setFiberLifecycle (freshFiber (anchorComponent True) Root) (Active id EmptyView))
  Root5 : Root45LiveCell 5 (setFiberLifecycle (freshFiber (anchorComponent False) Root) (Active id EmptyView))
