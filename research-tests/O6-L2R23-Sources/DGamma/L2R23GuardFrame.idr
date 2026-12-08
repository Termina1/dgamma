module DGamma.L2R23GuardFrame

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4ProgressReliance
import DGamma.L2R5Extensional
import Data.Bool
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| A successful finite declaration guard excludes overlap with every
||| actual lookup, irrespective of how far into the registry it is found.
export
0 clearAtLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (ask : CoeffectSpec key) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  (wanted : name) -> (payload : Fiber name key value world error) ->
  (0 found : lookupEntries {key = name} {value = FiberAt name key value world error} @{ne} wanted entries = Just payload) ->
  (0 free : provisionsDisjointFrom {name} {key} {world} {error} {value} @{ke} ask entries = True) ->
  not (provisionOverlap @{ke} ask (componentProvisions (fiberComponent payload))) = True
clearAtLookup ne ke ask [] wanted payload found free = case found of Refl impossible
clearAtLookup {name} {key} {world} {error} {value}
  ne ke ask (Bind current headFiber :: rest) wanted payload found free =
  consume (decEq @{ne} wanted current) Refl found
  where
    0 consume : (seen : Dec (wanted = current)) -> (0 obs : decEq @{ne} wanted current = seen) ->
      (0 look : lookupEntries {key = name} {value = FiberAt name key value world error} @{ne} wanted (Bind current headFiber :: rest) = Just payload) ->
      not (provisionOverlap @{ke} ask (componentProvisions (fiberComponent payload))) = True
    consume (Yes same) obs look = case same of
      Refl => case justInjective (replace {p = \r => r = Just payload}
          (rewrite obs in Refl) look) of
        Refl => boolAndLeft _ _ free
    consume (No different) obs look = clearAtLookup {name} {key} {world} {error} {value} ne ke ask rest wanted payload
      (replace {p = \r => r = Just payload} (rewrite obs in Refl) look)
      (boolAndRight _ _ free)

||| Rebuild the finite executable guard from per-entry checks. The fold
||| asks about the actual target entries, not a purported list ordering.
export
0 guardFromEntries : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ke : DecEq key) -> (ask : CoeffectSpec key) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  (0 each : (n : name) -> (f : Fiber name key value world error) ->
    Elem (Bind n f) entries -> not (provisionOverlap @{ke} ask (componentProvisions (fiberComponent f))) = True) ->
  provisionsDisjointFrom {name} {key} {world} {error} {value} @{ke} ask entries = True
guardFromEntries ke ask [] each = Refl
guardFromEntries {name} {key} {world} {error} {value} ke ask (Bind n f :: rest) each =
  rewrite each n f Here in
    guardFromEntries {name} {key} {world} {error} {value} ke ask rest (\later, payload, member => each later payload (There member))

||| The actual OInsert declaration guard factors through name lookup.
||| No equality of binding order, dictionaries, or uniqueness proofs is used.
export
0 provisionGuardExtensional : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (ask : CoeffectSpec key) ->
  (source, target : SystemState name key value world error) ->
  (0 same : RegistryExtensional name key world error value ne source target) ->
  provisionsDisjointFrom {name} {key} {world} {error} {value} @{ke} ask (bindings (registry source)) =
  provisionsDisjointFrom {name} {key} {world} {error} {value} @{ke} ask (bindings (registry target))
provisionGuardExtensional {name} {key} {world} {error} {value} ne ke ask
  (MkSystemState _ (MkCoeffectContext source uniqueSource)) (MkSystemState _ (MkCoeffectContext target uniqueTarget)) same =
  compareGuards
    (provisionsDisjointFrom {name} {key} {world} {error} {value} @{ke} ask source)
    (provisionsDisjointFrom {name} {key} {world} {error} {value} @{ke} ask target)
    (transfer source target uniqueTarget (extensionalLookup same))
    (transfer target source uniqueSource (\wanted => sym (extensionalLookup same wanted)))
  where
    0 transfer : (left, right : List (Binding name (FiberAt name key value world error))) ->
      (0 unique : UniqueKeys (bindingKeys right)) ->
      (0 related : (n : name) -> lookupEntries {key = name} {value = FiberAt name key value world error} @{ne} n left =
        lookupEntries {key = name} {value = FiberAt name key value world error} @{ne} n right) ->
      (0 valid : provisionsDisjointFrom {name} {key} {world} {error} {value} @{ke} ask left = True) ->
      provisionsDisjointFrom {name} {key} {world} {error} {value} @{ke} ask right = True
    transfer left right unique related valid = guardFromEntries {name} {key} {world} {error} {value} ke ask right
      (\n, payload, member => clearAtLookup {name} {key} {world} {error} {value} ne ke ask left n payload
        (trans (related n) (lookupEntryFromElem {key = name} {value = FiberAt name key value world error} ne right unique member)) valid)
    0 compareGuards : (l, r : Bool) -> (0 lr : (0 holds : l = True) -> r = True) -> (0 rl : (0 holds : r = True) -> l = True) -> l = r
    compareGuards False False lr rl = Refl
    compareGuards True True lr rl = Refl
    compareGuards True False lr rl = absurd (lr Refl)
    compareGuards False True lr rl = absurd (rl Refl)
