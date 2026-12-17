module DGamma.R255GeneratedAtRead

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.R249LocatePhysicalRead

%default total
%unbound_implicits off

||| Reify a successful child insertion read as a typed registration on
||| the exact tape with the exact native coordinate.
public export
0 r255GeneratedAtRead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} ->
  (trace : Transitions initial final) -> (ordinal : Nat) ->
  (child, parent : name) -> (component : Component key value world error) ->
  rawClosingActionAt name key world error value ordinal trace = Just (OInsert child (ChildOf parent) component) ->
  (birth : LocatedGeneratedRegistration child parent component trace ** registrationOrdinal birth = ordinal)
r255GeneratedAtRead trace ordinal child parent component seen =
  case r249LocatePhysicalRead trace ordinal (OInsert child (ChildOf parent) component) seen of
    (MkLocatedActionOccurrence before afterState earlier edge tail labelled split ** positioned) =>
      (MkLocatedGeneratedRegistration before afterState earlier edge tail labelled split ** positioned)
