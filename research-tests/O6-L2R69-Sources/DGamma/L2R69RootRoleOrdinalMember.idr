module DGamma.L2R69RootRoleOrdinalMember

import DGamma.L2R32LocatedWord
import DGamma.L2R69RootRoleOrdinals
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat

%default total
%unbound_implicits off

||| Membership at the offset slot follows the complete physical prefix,
||| including all non-root edges. No comparison of owner names is used.
export
0 rootRoleOrdinalMember : {name : Type} -> (offset : Nat) -> (roles : List (Maybe (Either name name))) ->
  (slot : Nat) -> (actor : name) -> (0 read : wordSlot slot roles = Just (Just (Left actor))) ->
  Elem (offset + slot) (rootRoleOrdinals offset roles)
rootRoleOrdinalMember offset [] slot actor Refl impossible
rootRoleOrdinalMember offset (Just (Left root) :: later) Z actor read =
  replace {p = \n => Elem n (offset :: rootRoleOrdinals (S offset) later)} (sym (plusZeroRightNeutral offset)) Here
rootRoleOrdinalMember offset (Just (Left root) :: later) (S slot) actor read =
  replace {p = \n => Elem n (offset :: rootRoleOrdinals (S offset) later)} (plusSuccRightSucc offset slot)
    (There (rootRoleOrdinalMember (S offset) later slot actor read))
rootRoleOrdinalMember offset (Just (Right root) :: later) Z actor Refl impossible
rootRoleOrdinalMember offset (Just (Right root) :: later) (S slot) actor read =
  replace {p = \n => Elem n (rootRoleOrdinals (S offset) later)} (plusSuccRightSucc offset slot)
    (rootRoleOrdinalMember (S offset) later slot actor read)
rootRoleOrdinalMember offset (Nothing :: later) Z actor Refl impossible
rootRoleOrdinalMember offset (Nothing :: later) (S slot) actor read =
  replace {p = \n => Elem n (rootRoleOrdinals (S offset) later)} (plusSuccRightSucc offset slot)
    (rootRoleOrdinalMember (S offset) later slot actor read)
