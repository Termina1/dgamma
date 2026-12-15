module DGamma.L2R69RootRoleMember

import DGamma.L2R32LocatedWord
import DGamma.L2R69RoleRootNames
import Data.List
import Data.List.Elem
import Data.Maybe

%default total
%unbound_implicits off

||| A root role observed at any physical slot belongs to the filtered
||| root owners. Filtering itself is not used to locate the slot.
export
0 rootRoleMember : {name : Type} -> (roles : List (Maybe (Either name name))) ->
  (slot : Nat) -> (root : name) -> (0 read : wordSlot slot roles = Just (Just (Left root))) ->
  Elem root (roleRootNames roles)
rootRoleMember [] slot root Refl impossible
rootRoleMember (Just (Left actor) :: later) Z root read = case read of Refl => Here
rootRoleMember (Just (Left actor) :: later) (S slot) root read = There (rootRoleMember later slot root read)
rootRoleMember (Just (Right _) :: later) Z root Refl impossible
rootRoleMember (Just (Right _) :: later) (S slot) root read = rootRoleMember later slot root read
rootRoleMember (Nothing :: later) Z root Refl impossible
rootRoleMember (Nothing :: later) (S slot) root read = rootRoleMember later slot root read
