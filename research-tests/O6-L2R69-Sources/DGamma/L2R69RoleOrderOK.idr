module DGamma.L2R69RoleOrderOK

import DGamma.Calculus
import DGamma.L2R69RoleRootNames
import Decidable.Equality

%default total
%unbound_implicits off

||| Executable check of the ordering clause: no lifecycle edge has a
||| later root birth of its own owner. No component comparison is made.
public export
roleOrderOK : {name : Type} -> (ne : DecEq name) -> List (Maybe (Either name name)) -> Bool
roleOrderOK ne [] = True
roleOrderOK ne (Just (Right actor) :: later) =
  not (elemDec @{ne} actor (roleRootNames later)) && roleOrderOK ne later
roleOrderOK ne (Just (Left _) :: later) = roleOrderOK ne later
roleOrderOK ne (Nothing :: later) = roleOrderOK ne later
