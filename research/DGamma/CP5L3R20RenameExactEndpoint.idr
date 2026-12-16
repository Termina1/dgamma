module DGamma.CP5L3R20RenameExactEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R20ForwardFromInverse
import DGamma.CP5L3R20RenameEndpointRow
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Extensional transport of the entire production endpoint predicate at
||| the same historical tree. Tables read the forward map; controls are
||| reindexed using the backward observations and inverse laws.
public export
0 l3r20RenameExactEndpoint :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {leftFirst, leftFinal, rightFirst, rightFinal : SystemState name key value world error} ->
  {left : Transitions leftFirst leftFinal} -> {right : Transitions rightFirst rightFinal} ->
  {history : RegistrationGenerationBijection name} ->
  {tree : RegistrationCorrespondenceByGeneration nameEq history left right} ->
  {old, new : NameBijection name} ->
  (0 forward : (actor : name) -> renameForward old actor = renameForward new actor) ->
  (0 backward : (actor : name) -> renameBackward old actor = renameBackward new actor) ->
  SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq tree old ->
  SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq tree new
l3r20RenameExactEndpoint {key} {value} {nameEq} {keyEq} {rightFinal} forward backward witnessed =
  MkSystemEquivalentByRenamingModuloVestigial (exactRenamedAmbient witnessed)
    (\actor, k => trans (exactRenamedTables witnessed actor k)
      (cong (\target => lookupBinding {key = key} {value = value} @{keyEq} k
        (effectTables (projectEffectState @{nameEq} rightFinal) target)) (forward actor)))
    (\actor => l3r20RenameEndpointRow (l3r20ForwardFromInverse backward) actor
      (controlsModuloVestigial witnessed actor))
