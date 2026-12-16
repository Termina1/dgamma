module DGamma.L2R91CheckAcceptedParentPath

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R91AcceptedParentPath
import DGamma.L2R91FixedRegistryLookupDecision
import DGamma.L2R91MembershipDecision

%default total
%unbound_implicits off

||| Reinterpret the exact resident rows and noncycle observations of one
||| accepted path at that same target registry. No equation between
||| independent parent-chain checks at arbitrary registry objects is used.
export
0 checkAcceptedParentPath : {name, key, world, error : Type} -> {value : key -> Type} ->
  (left, right : DecEq name) -> (cells : Registry name key value world error) ->
  {fuel : Nat} -> {seen : List name} -> {current : name} ->
  (path : AcceptedParentPath {name} {key} {world} {error} {value} left cells fuel seen current) ->
  parentChainInvariant @{right} {name} {key} {world} {error} {value} fuel seen current cells = True
checkAcceptedParentPath left right cells {current} (PathRoot row found relation) =
  rewrite trans (sym (fixedRegistryLookupDecision left right current cells)) found in
  rewrite relation in Refl
checkAcceptedParentPath left right cells {seen} {current} (PathChild row parent found relation notSeen tail) =
  rewrite trans (sym (fixedRegistryLookupDecision left right current cells)) found in
  rewrite relation in
  rewrite trans (sym (membershipDecision left right parent seen)) notSeen in
  checkAcceptedParentPath left right cells tail
