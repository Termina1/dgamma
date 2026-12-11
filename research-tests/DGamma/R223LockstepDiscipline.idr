module DGamma.R223LockstepDiscipline

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R223Lockstep
import Decidable.Equality


%default total
%unbound_implicits off

||| Exact action and before-state are enough to transport only the local
||| rank/source witness at each actual registration.
export
0 lockstepRegistrationProvenance :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) ->
  {initial, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions initial leftEnd} -> {right : Transitions initial rightEnd} ->
  NativeLockstep left right -> RegistrationProvenance protocol nameEq left ->
  RegistrationProvenance protocol nameEq right
lockstepRegistrationProvenance protocol nameEq NativeTogetherEnd RegistrationProvenanceEnd =
  RegistrationProvenanceEnd
lockstepRegistrationProvenance protocol nameEq (NativeTogether {first} l r ls rs a t tails)
  (RegistrationProvenanceStep _ _ current future) =
    RegistrationProvenanceStep r rs
      (replace {p = \action => RegistrationStepProvenance protocol nameEq action first} a current)
      (lockstepRegistrationProvenance protocol nameEq tails future)
