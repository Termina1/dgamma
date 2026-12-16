module DGamma.L2R108EarlyRoot

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus

%default total
%unbound_implicits off

||| Executable endpoint of the early Root, indexed by its exact source.
public export
record EarlyRoot {name, key, world, error : Type} {value : key -> Type}
    (ne : DecEq name) (ke : DecEq key) (root : name) (moving : Component key value world error)
    (0 before : SystemState name key value world error) where
  constructor ReachedEarlyRoot
  earlyState : SystemState name key value world error
  0 earlyChecked : checkedApplyAction @{ne} @{ke} (OInsert root Root moving) before = Just (OInsertTag, earlyState)
