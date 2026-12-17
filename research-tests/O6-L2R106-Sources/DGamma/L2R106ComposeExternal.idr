module DGamma.L2R106ComposeExternal

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Compose the inductive external alignment on an identical middle tape.
||| A middle edge classified as both external and internal is impossible.
export
0 composeExternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne : DecEq name} -> {0 a, b, c, d, e, f : SystemState name key value world error} ->
  {0 left : Transitions a b} -> {0 middle : Transitions c d} -> {0 right : Transitions e f} ->
  SameExternalOrchestration ne left middle -> SameExternalOrchestration ne middle right ->
  SameExternalOrchestration ne left right
composeExternal SameExternalOrchestrationEnd SameExternalOrchestrationEnd = SameExternalOrchestrationEnd
composeExternal (SkipLeftInternal edge rest internal ahead) second =
  SkipLeftInternal edge rest internal (composeExternal ahead second)
composeExternal first (SkipRightInternal edge rest internal ahead) =
  SkipRightInternal edge rest internal (composeExternal first ahead)
composeExternal (SkipRightInternal _ _ _ ahead) (SkipLeftInternal _ _ _ later) = composeExternal ahead later
composeExternal (SkipRightInternal _ _ internal _) (MatchExternalInput _ _ _ external _ _ _ _ _ _) =
  void (internal external)
composeExternal (MatchExternalInput _ _ _ _ _ _ external _ _ _) (SkipLeftInternal _ _ internal _) =
  void (internal external)
composeExternal (MatchExternalInput action edge rest external _ _ _ edgeAction middleAction ahead)
    (MatchExternalInput _ _ _ _ far farRest farExternal laterMiddleAction farAction later) =
  MatchExternalInput action edge rest external far farRest farExternal edgeAction
    (trans farAction (trans (sym laterMiddleAction) middleAction)) (composeExternal ahead later)
