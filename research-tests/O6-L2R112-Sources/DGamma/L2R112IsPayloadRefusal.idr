module DGamma.L2R112IsPayloadRefusal

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R111RequestedPayloadResult

%default total
%unbound_implicits off

||| Classification only: keep the complete original refusal value, rather
||| than replacing it with a Boolean or an invented fuel-stop.
public export
0 IsPayloadRefusal : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {0 a, z : SystemState name key value world error} -> {0 run : Transitions a z} ->
  {0 orig : DGamma.CP3.AvailabilityTrace name key world error value run} -> {0 slot : Nat} ->
  RequestedPayloadResult ne ke initialName initialKey owner child orig slot -> Type
IsPayloadRefusal (RequestedOutside _) = Unit
IsPayloadRefusal (RequestedNotRoot _ _) = Unit
IsPayloadRefusal (RequestedShort _ _) = Unit
IsPayloadRefusal (RequestedRefused _ _ _) = Unit
IsPayloadRefusal (RequestedReached _ _ _) = Void
