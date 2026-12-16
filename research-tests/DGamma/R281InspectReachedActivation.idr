module DGamma.R281InspectReachedActivation

import DGamma.Calculus
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R259ActivationFacts
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect the reached right transition itself. Preserve orchestration,
||| an unrecognized action/tag pair, or an activation by a different actor
||| separately; none of those results is authority for a crossing.
public export
0 r281InspectReachedActivation :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (expected : name) ->
  {before, next : SystemState name key value world error} -> (edge : Transition before next) ->
  Either (Either (PaperOrchestrationStep edge)
    (Either (r259ReadActivation (transitionAction edge) (transitionTag edge) = Nothing)
      (PaperActivationStep edge, Not (transitionActor edge = expected))))
    (PaperActivationStep edge, transitionActor edge = expected)
r281InspectReachedActivation {name} {key} {world} {error} {value} nameEq expected edge =
  inspectAction (transitionAction edge) Refl
  where
    0 Verdict : Type
    Verdict = Either (Either (PaperOrchestrationStep edge)
      (Either (r259ReadActivation (transitionAction edge) (transitionTag edge) = Nothing)
        (PaperActivationStep edge, Not (transitionActor edge = expected))))
        (PaperActivationStep edge, transitionActor edge = expected)

    0 inspectRule : (observed : Maybe (R259ActivationKind (transitionAction edge) (transitionTag edge))) ->
      r259ReadActivation (transitionAction edge) (transitionTag edge) = observed -> Verdict
    inspectRule Nothing failed = Left (Right (Left failed))
    inspectRule (Just kind) _ = case r259ActivationFacts edge kind Refl Refl of
      (paper, _) => case decEq @{nameEq} (transitionActor edge) expected of
        No other => Left (Right (Right (paper, other)))
        Yes owns => Right (paper, owns)

    0 inspectAction : (actual : Action name key value world error) -> transitionAction edge = actual -> Verdict
    inspectAction (OInsert _ _ _) actual = Left (Left (PaperInsertStep actual))
    inspectAction (ORetire _) actual = Left (Left (PaperRetireStep actual))
    inspectAction (ORemove _) actual = Left (Left (PaperRemoveStep actual))
    inspectAction _ _ = inspectRule (r259ReadActivation (transitionAction edge) (transitionTag edge)) Refl
