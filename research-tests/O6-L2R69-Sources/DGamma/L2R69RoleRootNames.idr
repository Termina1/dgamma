module DGamma.L2R69RoleRootNames

%default total
%unbound_implicits off

||| Collect root-role owners only, for the suffix check in the lifecycle
||| ordering validator. This does not classify attached bundle members.
public export
roleRootNames : {name : Type} -> List (Maybe (Either name name)) -> List name
roleRootNames [] = []
roleRootNames (Just (Left actor) :: later) = actor :: roleRootNames later
roleRootNames (Just (Right _) :: later) = roleRootNames later
roleRootNames (Nothing :: later) = roleRootNames later
