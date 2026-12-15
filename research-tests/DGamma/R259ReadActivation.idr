module DGamma.R259ReadActivation

import DGamma.Calculus
import DGamma.R259ActivationKind

%default total
%unbound_implicits off

public export
r259ReadActivation : {name, key, world, error : Type} -> {value : key -> Type} ->
  (request : Action name key value world error) -> (tag : RuleTag) -> Maybe (R259ActivationKind request tag)
r259ReadActivation (LBegin actor) LBeginTag = Just (R259Begin actor)
r259ReadActivation (LAdvance actor) LIterTag = Just (R259Iter actor)
r259ReadActivation (LAdvance actor) LFinishTag = Just (R259Finish actor)
r259ReadActivation _ _ = Nothing
