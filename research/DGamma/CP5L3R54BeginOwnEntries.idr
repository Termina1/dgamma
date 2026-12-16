module DGamma.CP5L3R54BeginOwnEntries

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionFrames
import DGamma.Metatheory
import DGamma.Unified
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual L-Begin reads the own context it has, not a new empty table.
public export
0 l3r54BeginOwnEntries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {pre, opened : SystemState name key value world error} ->
  BeginStep nameEq keyEq actor pre opened ->
  bindings (effectTables (projectEffectState @{nameEq} pre) actor) =
  bindings (effectTables (projectEffectState @{nameEq} opened) actor)
l3r54BeginOwnEntries nameEq keyEq actor {pre} {opened} opening =
  case actualTransitionEffectFrame nameEq keyEq (LBegin actor) LBeginTag pre opened (beginEquation opening) of
    MkActualEffectFrame (PartialDefined related) => tablesExact related actor
