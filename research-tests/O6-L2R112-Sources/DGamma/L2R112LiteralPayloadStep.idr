module DGamma.L2R112LiteralPayloadStep

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R111DiscoverRequestedPayload
import DGamma.L2R111RequestedPayloadResult
import DGamma.L2R111RequestedPayloadSuccess
import DGamma.L2R112NativeInput
import DGamma.L2R112AdvanceNative
import DGamma.L2R112RequestPayload

%default total
%unbound_implicits off

||| Exactly one literal R111 success at the stated physical ordinal. The
||| target is the complete advanced input, not a snapshot-equivalent tape.
public export
data LiteralPayloadStep : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} -> {0 initial : SystemState name key value world error} ->
  (0 ne : DecEq name) -> (0 ke : DecEq key) -> (0 owner, child : name) ->
  (0 source : NativeInput initialName initialKey initial) -> (0 slot : Nat) ->
  (0 reached : NativeInput initialName initialKey initial) -> Type where
  LiteralPayloadMove : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
    {0 initial : SystemState name key value world error} -> {0 source : NativeInput initialName initialKey initial} -> {0 slot : Nat} ->
    (hit : RootBirthAt (tape source) slot) -> (five : FiveBeforeBirth hit) ->
    (success : RequestedPayloadSuccess ne ke initialName initialKey owner child hit five (availability source)) ->
    (0 literal : requestPayload ne ke owner child source slot = RequestedReached hit five success) ->
    LiteralPayloadStep ne ke owner child source slot (advanceNative source success)
