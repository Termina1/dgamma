module DGamma.R250RuleReadAt

import DGamma.Calculus

%default total
%unbound_implicits off

||| Unfiltered physical read of an action and its native checked tag.
public export
0 r250RuleReadAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} ->
  Nat -> Transitions initial final -> Maybe (Action name key value world error, RuleTag)
r250RuleReadAt ordinal NoTransitions = Nothing
r250RuleReadAt Z (MoreTransitions (Fired ne ke request tag checked) rest) = Just (request, tag)
r250RuleReadAt (S ordinal) (MoreTransitions edge rest) = r250RuleReadAt ordinal rest
