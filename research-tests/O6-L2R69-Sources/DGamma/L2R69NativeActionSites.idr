module DGamma.L2R69NativeActionSites

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Full actions witnessed at their actual native slots on one tape.
||| No equality between these occurrences and other queries is stored.
public export
data NativeActionSites : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} ->
  (run : Transitions initial final) -> List (Nat, Action name key value world error) -> Type where
  NoNativeSites : {name, key, world, error : Type} -> {value : key -> Type} ->
    {initial, final : SystemState name key value world error} -> {run : Transitions initial final} ->
    NativeActionSites run []
  NativeSite : {name, key, world, error : Type} -> {value : key -> Type} ->
    {initial, final : SystemState name key value world error} -> {run : Transitions initial final} ->
    {sites : List (Nat, Action name key value world error)} -> {slot : Nat} ->
    {action : Action name key value world error} -> (occ : LocatedActionOccurrence action run) ->
    (0 atSlot : locatedActionOrdinal occ = slot) -> (0 rest : NativeActionSites run sites) ->
    NativeActionSites run ((slot, action) :: sites)
