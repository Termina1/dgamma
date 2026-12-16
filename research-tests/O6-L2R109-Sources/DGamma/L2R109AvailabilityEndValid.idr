module DGamma.L2R109AvailabilityEndValid

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R75NativeRequests
import DGamma.L2R95TransferRegistryAcceptance

%default total
%unbound_implicits off

||| Inspect the last actual checked edge of a known nonempty tape. No
||| replay and no equality of registry/state records are needed.
export
0 availabilityEndValid : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  (trail : DGamma.CP3.AvailabilityTrace name key world error value tape) ->
  {0 head : (Action name key value world error, RuleTag)} -> {0 tail : List (Action name key value world error, RuleTag)} ->
  (0 nonempty : nativeRequests tape = head :: tail) ->
  (ne : DecEq name) -> (ke : DecEq key) -> registryWellFormed @{ne} @{ke} z = True
availabilityEndValid (DGamma.CP3.AvailabilityEnd _) nonempty _ _ = case nonempty of Refl impossible
availabilityEndValid {name} {key} {world} {error} {value}
    (DGamma.CP3.AvailabilityStep source (Fired cn ck op tag checked) _ later) _ ne ke =
  lastAccepted later (\target, Refl => transferRegistryAcceptance cn ne ck ke target
    (checkedActionTargetValid cn ck op source target tag checked))
  where
    0 lastAccepted : {0 b, end : SystemState name key value world error} -> {0 run : Transitions b end} ->
      (remaining : DGamma.CP3.AvailabilityTrace name key world error value run) ->
      (0 accepted : (target : SystemState name key value world error) ->
        (0 same : b = target) -> registryWellFormed @{ne} @{ke} target = True) ->
      registryWellFormed @{ne} @{ke} end = True
    lastAccepted (DGamma.CP3.AvailabilityEnd final) accepted = accepted final Refl
    lastAccepted (DGamma.CP3.AvailabilityStep current (Fired pn pk action seen ran) _ rest) _ =
      lastAccepted rest (\target, Refl => transferRegistryAcceptance pn ne pk ke target
        (checkedActionTargetValid pn pk action current target seen ran))
