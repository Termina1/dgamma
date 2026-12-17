module DGamma.CP5L3R51ProjectionDecEq

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Edges carry their own checked action dictionaries. Fixing another
||| dictionary for reading cuts changes neither ambient nor any binding list.
public export
0 l3r51ProjectionDecEq :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (compareKeyEq : DecEq key) -> (leftEq, rightEq : DecEq name) ->
  (cut : SystemState name key value world error) ->
  EffectStateRelated compareKeyEq (projectEffectState @{leftEq} cut) (projectEffectState @{rightEq} cut)
l3r51ProjectionDecEq {name} {key} {world} {error} {value} compareKeyEq leftEq rightEq cut =
  MkEffectStateRelated Refl (\selected =>
    inspect selected (lookupFiber @{leftEq} selected (registry cut)) Refl
      (sym (lookupFiberDecEqCoherent leftEq rightEq selected (registry cut))))
  where
    0 inspect : (selected : name) -> (found : Maybe (Fiber name key value world error)) ->
      lookupFiber @{leftEq} selected (registry cut) = found ->
      lookupFiber @{rightEq} selected (registry cut) = found ->
      bindings (effectTables (projectEffectState @{leftEq} cut) selected) =
      bindings (effectTables (projectEffectState @{rightEq} cut) selected)
    inspect _ Nothing left right = rewrite left in rewrite right in Refl
    inspect _ (Just _) left right = rewrite left in rewrite right in Refl
