module DGamma.L2R112ChildTapeSearch

import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R112ChildSite

%default total
%unbound_implicits off

||| The negative branch forbids any located insertion of the raw name;
||| the positive branch returns its physical old location.
public export
data ChildTapeSearch : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  {0 a, z : SystemState name key value world error} ->
  (0 child : name) -> (0 tape : Transitions a z) -> Type where
  TapeHasChild : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 a, z : SystemState name key value world error} -> {0 child : name} -> {0 tape : Transitions a z} ->
    (ordinal : Nat) -> (0 site : ChildSite tape child ordinal) -> ChildTapeSearch child tape
  TapeLacksChild : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 a, z : SystemState name key value world error} -> {0 child : name} -> {0 tape : Transitions a z} ->
    (0 absent : (parent : Parent name) -> (payload : Component key value world error) ->
      LocatedActionOccurrence (OInsert child parent payload) tape -> Void) -> ChildTapeSearch child tape
