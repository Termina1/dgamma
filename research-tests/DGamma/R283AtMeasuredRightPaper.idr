module DGamma.R283AtMeasuredRightPaper

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.R239PhysicalTail
import DGamma.R259ActivationKind
import DGamma.R259ActivationFacts

%default total
%unbound_implicits off

||| At the measured slot, derive the actual paper-activation rule and
||| independently check the reached right actor against the selected owner.
||| Neither result establishes the left row/parent or foreign-name guards.
public export
0 r283AtMeasuredRightPaper :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {wordAction, reachedAction : Action name key value world error} -> {tag : RuleTag} -> {slot : Nat} ->
  (nameEq : DecEq name) -> (expected : name) ->
  (site : R239MeasuredSite wordAction tag slot tape) -> (hit : LocatedActionOccurrence reachedAction tape) ->
  (0 sameSlot : locatedActionOrdinal hit = slot) -> R259ActivationKind wordAction tag ->
  (PaperActivationStep (locatedTransition hit), Dec (transitionActor (locatedTransition hit) = expected))
r283AtMeasuredRightPaper {tape} nameEq expected site hit sameSlot kind =
  case o19SamePhysicalLabels (o19LocatedPhysical hit)
    (replace {p = \q => O19PhysicalAt (locatedTransition (actualOccurrence site)) q tape}
      (trans (actualOrdinal site) (sym sameSlot)) (o19LocatedPhysical (actualOccurrence site))) of
        (label, ruleExact, _) => (Builtin.fst (r259ActivationFacts (locatedTransition hit) kind
          (trans label (locatedAction (actualOccurrence site))) (trans ruleExact (actualRule site))),
          decEq @{nameEq} (transitionActor (locatedTransition hit)) expected)
