module DGamma.CP5L3R22VoidRenamedTables

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The all-name effect-table clause for the Void-key specialization.
||| No individual key lookup can be demanded, even at an absent name.
public export
0 l3r22VoidRenamedTables :
  {name : Type} -> (nameEq : DecEq name) -> (keyEq : DecEq Void) -> (renaming : NameBijection name) ->
  (left, right : SystemState name Void (const Unit) Unit Void) ->
  (actor : name) -> (key : Void) ->
  lookupBinding @{keyEq} {key = Void} {value = const Unit} key (effectTables (projectEffectState @{nameEq} left) actor) =
  lookupBinding @{keyEq} {key = Void} {value = const Unit} key (effectTables (projectEffectState @{nameEq} right) (renameForward renaming actor))
l3r22VoidRenamedTables nameEq keyEq renaming left right actor impossibleKey = absurd impossibleKey
