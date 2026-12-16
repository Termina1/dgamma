module DGamma.L2R95NativeCutValidity

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R72PhysicalCut
import DGamma.L2R95TransferRegistryAcceptance
import DGamma.L2R95NativeCheckedTargetValid

%default total
%unbound_implicits off

||| Validity at the literal cut state follows from original initial
||| acceptance when empty, or from the real last Fired target otherwise.
||| No source admission is inferred from a packet edge's target test.
export
0 nativeCutValidity : {name, key, world, error : Type} -> {value : key -> Type} ->
  (oldName, ne : DecEq name) -> (oldKey, ke : DecEq key) ->
  {0 start, end : SystemState name key value world error} -> {0 run : Transitions start end} ->
  {0 ordinal : Nat} -> (cut : PhysicalCut run ordinal) -> (0 initial : registryWellFormed @{oldName} @{oldKey} start = True) ->
  registryWellFormed @{ne} @{ke} (cutState cut) = True
nativeCutValidity {name} {key} {world} {error} {value} oldName ne oldKey ke cut initial =
  atEnd (cutPrefix cut) initial
  where
    0 fromLast : {0 a, b, z : SystemState name key value world error} ->
      (edge : Transition a b) -> (tail : Transitions b z) -> registryWellFormed @{ne} @{ke} z = True
    fromLast edge NoTransitions = nativeCheckedTargetValid ne ke edge
    fromLast edge (MoreTransitions next tail) = fromLast next tail

    0 atEnd : {0 a, b : SystemState name key value world error} -> (history : Transitions a b) ->
      (0 accepted : registryWellFormed @{oldName} @{oldKey} a = True) -> registryWellFormed @{ne} @{ke} b = True
    atEnd NoTransitions accepted = transferRegistryAcceptance oldName ne oldKey ke _ accepted
    atEnd (MoreTransitions edge tail) _ = fromLast edge tail
