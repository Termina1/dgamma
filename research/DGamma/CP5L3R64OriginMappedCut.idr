module DGamma.CP5L3R64OriginMappedCut

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The literal common empty-registry origin agrees under the supplied
||| map. Ambient is the real shared initial world, not a chosen unit.
public export
0 l3r64OriginMappedCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (raw : NameBijection name) ->
  (initial : SystemState name key value world error) -> (0 empty : bindings (registry initial) = []) ->
  L3R64MappedProjectedCut raw (projectEffectState @{nameEq} initial) (projectEffectState @{nameEq} initial)
l3r64OriginMappedCut nameEq raw (MkSystemState _ (MkCoeffectContext [] _)) _ =
  MkL3R64MappedProjectedCut Refl (\_ => Refl)
l3r64OriginMappedCut nameEq raw (MkSystemState _ (MkCoeffectContext (_ :: _) _)) empty = case empty of Refl impossible
