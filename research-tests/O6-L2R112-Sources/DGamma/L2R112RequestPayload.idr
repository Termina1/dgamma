module DGamma.L2R112RequestPayload

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R111DiscoverRequestedPayload
import DGamma.L2R111RequestedPayloadResult
import DGamma.L2R112NativeInput

%default total
%unbound_implicits off

||| Definitionally the literal R111 invocation with the same input tape,
||| production availability, and both decision pairs and initial proofs.
public export
requestPayload : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child : name) ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} ->
  {initial : SystemState name key value world error} ->
  (input : NativeInput initialName initialKey initial) -> (ordinal : Nat) ->
  RequestedPayloadResult ne ke initialName initialKey owner child (availability input) ordinal
requestPayload ne ke owner child {initialName} {initialKey} input ordinal =
  discoverRequestedPayload ne ke owner child (tape input) (availability input) ordinal
    {initialName} {initialKey} (initialValid input) (tapeUnique input)
