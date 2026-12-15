module DGamma.L2R69RootRoleOrdinals

%default total
%unbound_implicits off

||| Collect the physical root-role slots; every label advances the
||| ordinal. This is not a classification by raw owner name.
public export
rootRoleOrdinals : {name : Type} -> Nat -> List (Maybe (Either name name)) -> List Nat
rootRoleOrdinals next [] = []
rootRoleOrdinals next (Just (Left _) :: later) = next :: rootRoleOrdinals (S next) later
rootRoleOrdinals next (Just (Right _) :: later) = rootRoleOrdinals (S next) later
rootRoleOrdinals next (Nothing :: later) = rootRoleOrdinals (S next) later
