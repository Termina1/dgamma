module DGamma.CP5L3R53InstalledPayloadReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R53EvaluateOwnTable
import DGamma.CP5L3R53OriginalOwnTableRun
import DGamma.CP5L3R53OwnedProviderRead
import DGamma.CP5L3R53OwnTableEvalReadback
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the demanded original endpoint payload by the forward own
||| program at its real captures from its real Begin seed.
public export
0 l3r53InstalledPayloadReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  (body : L3R48OriginalUndo nameEq keyEq actor tape component parent bit table undo view) ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  registryWellFormed @{nameEq} @{keyEq} first = True ->
  (wanted : key) -> (provided : value wanted) ->
  providerValueAt @{nameEq} @{keyEq} actor wanted last = Just provided ->
  (capability : DepValues key value (dependencies (componentDependencies component)) ** captures : List world **
    ( resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        (dependencies (componentDependencies component)) view (registry last) = Just capability,
      (l3r53EvaluateOwnTable keyEq component capability (componentProgram component) captures (ownedValues (nativeSeedTable body))
        >>= lookupBinding @{keyEq} wanted) = Just provided ))
l3r53InstalledPayloadReadback {nameEq} {keyEq} {actor} {last} {component} {parent} {bit} {table} {undo} {view}
    body aligned valid wanted provided reached =
  case l3r53OriginalOwnTableRun body aligned valid of
    (capability ** (committed, ownRun)) => case l3r53OwnTableEvalReadback ownRun of
      (captures ** exact) => (capability ** captures **
        ( committed,
          trans (cong (\computed => computed >>= lookupBinding @{keyEq} wanted) exact)
            (trans (sym (l3r53OwnedProviderRead nameEq keyEq actor wanted last
              (MkFiber component parent bit table (Active undo view)) (originalUndoLookup body))) reached) ))
