module DGamma.CP5ReachedKeywiseEffects

import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.Metatheory
import DGamma.Unified
import Decidable.Equality

%default total
%unbound_implicits off

||| The clarified effect-only observation: keep ambient literally, but
||| observe each owned table by domain and its keys' Def. 33 equivalences,
||| not by ordered representations. This is not the literal ≈ of Def. 53.
public export
record KeywiseEffectAgreement
  {name, key, world : Type} {value : key -> Type}
  (keyEq : DecEq key) (values : (k : key) -> Equivalence (value k))
  (rho : NameBijection name) (left, right : EffectState name key value world) where
  constructor MkKeywiseEffectAgreement
  0 sameAmbient : effectAmbient left = effectAmbient right
  0 relatedOwnedTables : (owner : name) ->
    TableRelated @{keyEq} values (effectTables left owner) (effectTables right (renameForward rho owner))

export
0 keywiseFromExactRows :
  {name, key, world : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (values : (k : key) -> Equivalence (value k)) ->
  {rho : NameBijection name} -> {left, right : EffectState name key value world} ->
  L3R64MappedProjectedCut rho left right -> KeywiseEffectAgreement keyEq values rho left right
keywiseFromExactRows keyEq values {rho} {left} {right} exact = MkKeywiseEffectAgreement (cutAmbient exact)
  (\owner, k => readTable k (effectTables left owner) (effectTables right (renameForward rho owner)) (cutRows exact owner))
  where
    0 readTable : (k : key) -> (a, b : CoeffectContext key value) -> bindings a = bindings b ->
      MaybeRelated (value k) (relation (values k)) (lookupBinding @{keyEq} k a) (lookupBinding @{keyEq} k b)
    readTable k (MkCoeffectContext entries _) (MkCoeffectContext other _) rows =
      rewrite rows in maybeRelatedRefl (values k) (lookupEntries @{keyEq} k other)
