module DGamma.R247LocatedBeforeValid

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Derive well-formedness of the actual pre-action cut from the sealed
||| global replay's initial state and its aligned native prefix.
public export
0 r247LocatedBeforeValid :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq tape ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action tape) ->
  registryWellFormed @{nameEq} @{keyEq} {name} {key} {value} {world} {error} (actionBeforeState hit) = True
r247LocatedBeforeValid {name} {key} {world} {error} {value} protocol nameEq keyEq bundle hit =
  alignedTraceWellFormedEnd nameEq keyEq (beforeActionOccurrence hit)
    (fst (alignedAppendSplit (beforeActionOccurrence hit) (MoreTransitions (locatedTransition hit) (afterActionOccurrence hit))
      (replace {p = AlignedTransitions name key world error value nameEq keyEq}
        (sym (actionOccurrenceDecomposition hit)) (replayAligned bundle)))) (replayInitialWellFormed bundle)
