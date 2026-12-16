module DGamma.L2R106ReflexiveExternal

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72ClassifyExternal

%default total
%unbound_implicits off

||| Reflexivity classifies each shared edge at its actual source.
export
0 reflexiveExternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} ->
  (ne : DecEq name) -> (tape : Transitions a z) -> SameExternalOrchestration ne tape tape
reflexiveExternal ne NoTransitions = SameExternalOrchestrationEnd
reflexiveExternal ne (MoreTransitions edge rest) = case classifyExternal ne edge of
  Yes external => MatchExternalInput (transitionAction edge) edge rest external edge rest external Refl Refl
    (reflexiveExternal ne rest)
  No internal => SkipLeftInternal edge rest internal
    (SkipRightInternal edge rest internal (reflexiveExternal ne rest))
