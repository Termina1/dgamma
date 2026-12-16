module DGamma.L2R112NoFurtherPayload

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R111DiscoverRequestedPayload
import DGamma.L2R111RequestedPayloadResult
import DGamma.L2R111RequestedPayloadSuccess
import DGamma.L2R112NativeInput
import DGamma.L2R112RequestPayload

%default total
%unbound_implicits off

||| Exclude a literal R111 success at *every* requested ordinal, on this
||| exact input with these same names, decisions, trail and initial proofs.
public export
0 NoFurtherPayload : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child : name) ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} -> {initial : SystemState name key value world error} ->
  NativeInput initialName initialKey initial -> Type
NoFurtherPayload ne ke owner child input = {0 slot : Nat} ->
  (0 hit : RootBirthAt (tape input) slot) -> (0 five : FiveBeforeBirth hit) ->
  (0 result : RequestedPayloadSuccess ne ke initialName initialKey owner child hit five (availability input)) ->
  (0 literal : requestPayload ne ke owner child input slot = RequestedReached hit five result) -> Void
