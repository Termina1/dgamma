module DGamma.R287BeginUnavailable

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory

%default total
%unbound_implicits off

||| A checked Begin cannot open an absent or retired row. Retirement
||| blocks the target view; this is not a statement about installation.
public export
0 r287BeginUnavailable :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {before, afterState : SystemState name key value world error} ->
  BeginStep nameEq keyEq owner before afterState ->
  Either (lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry before) = Nothing)
    (row : Fiber name key value world error **
      (lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry before) = Just row, retired row = True)) -> Void
r287BeginUnavailable {name} {key} {world} {error} {value}
    nameEq keyEq owner {before} {afterState} begin unavailable =
  nothingIsNotJust (trans (sym rawAbsent)
    (checkedActionProjects nameEq keyEq (LBegin owner) before afterState LBeginTag (beginEquation begin)))
  where
    0 retiredBlocks : (row : Fiber name key value world error) -> retired row = True ->
      beginFiberAction @{nameEq} @{keyEq} owner row before = Nothing
    retiredBlocks (MkFiber _ _ False _ _) Refl impossible
    retiredBlocks (MkFiber _ _ True _ (Inactive Nothing)) _ = Refl
    retiredBlocks (MkFiber _ _ True _ (Inactive (Just _))) _ = Refl
    retiredBlocks (MkFiber _ _ True _ (Reloading _ _ _)) _ = Refl
    retiredBlocks (MkFiber _ _ True _ (Active _ _)) _ = Refl
    retiredBlocks (MkFiber _ _ True _ (Unloading _ _ _)) _ = Refl

    0 rawAbsent : applyAction @{nameEq} @{keyEq} (LBegin owner) before = Nothing
    rawAbsent = case unavailable of
      Left absent => rewrite absent in Refl
      Right (row ** (found, blocked)) => rewrite found in retiredBlocks row blocked
