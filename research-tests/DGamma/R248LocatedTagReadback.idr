module DGamma.R248LocatedTagReadback

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R240SealedHead
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the public location readback at the physical coordinate established
||| by the occurrence producer. The scalar scanner itself stays opaque.
public export
0 r248LocatedTagReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, end : SystemState name key value world error} ->
  (tape : Transitions initial end) -> {action : Action name key value world error} ->
  (hit : LocatedActionOccurrence action tape) -> {position : Nat} ->
  locatedActionOrdinal hit = position -> {tag : RuleTag} ->
  transitionTag (locatedTransition hit) = tag -> r240TagAt position tape = Just tag
r248LocatedTagReadback tape hit coordinate exact =
  trans (cong (\point => r240TagAt point tape) (sym coordinate))
    (trans (r240LocatedTagAt tape hit) (cong Just exact))
