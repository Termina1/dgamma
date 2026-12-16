module DGamma.L2R113ExcludeLiteralPayloadStep

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R111DiscoverRequestedPayload
import DGamma.L2R111RequestedPayloadResult
import DGamma.L2R111RequestedPayloadSuccess
import DGamma.L2R112NativeInput
import DGamma.L2R112RequestPayload
import DGamma.L2R112NoFurtherPayload
import DGamma.L2R112LiteralPayloadStep

%default total
%unbound_implicits off

||| Use a terminal exclusion on a supplied literal edge, not just on
||| the coordinate that the normalizer happened to try.
export
0 excludeLiteralPayloadStep : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {initial : SystemState name key value world error} -> {0 source, next : NativeInput initialName initialKey initial} ->
  {0 slot : Nat} -> (0 terminal : NoFurtherPayload ne ke owner child source) ->
  (0 move : LiteralPayloadStep ne ke owner child source slot next) -> Void
excludeLiteralPayloadStep terminal (LiteralPayloadMove hit five result literal) = terminal hit five result literal
