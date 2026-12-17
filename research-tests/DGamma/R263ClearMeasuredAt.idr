module DGamma.R263ClearMeasuredAt

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.R227EmptyRootSyntax
import DGamma.R239PhysicalTail
import DGamma.R240ActualOutcome
import DGamma.R263EmbedMeasured
import Data.Nat

%default total
%unbound_implicits off

||| Read a site inside a genuinely clear segment. Evidence is about both
||| labels at that particular ordinal, rather than about a matching name.
public export
0 r263ClearMeasuredAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {owner : name} -> {first, final : SystemState name key value world error} ->
  (segment : Transitions first final) -> NoLifecycleBy owner segment -> (at : Nat) ->
  LT at (transitionCount segment) ->
  (request : Action name key value world error ** tag : RuleTag **
    (R239MeasuredSite request tag at segment, isLifecycleAction request = True -> Not (actionOwner request = owner)))
r263ClearMeasuredAt NoTransitions NoLifecycleByEnd at bound impossible
r263ClearMeasuredAt (MoreTransitions edge rest) (NoLifecycleByStep _ _ skip clear) Z (LTESucc earlier) =
  (transitionAction edge ** transitionTag edge **
    (r240MeasureLabelled (MoreTransitions edge rest) NoTransitions edge rest Refl Refl Refl Refl,
     \life, owned => skip life (trans (o19TransitionActorOwner edge) owned)))
r263ClearMeasuredAt (MoreTransitions edge rest) (NoLifecycleByStep _ _ skip clear) (S at) (LTESucc earlier) =
  case r263ClearMeasuredAt rest clear at earlier of
    (request ** tag ** (site, safe)) => (request ** tag **
      (r263EmbedMeasured (MoreTransitions edge rest) (MoreTransitions edge NoTransitions) rest NoTransitions
        (cong (MoreTransitions edge) (emptyRootRightIdentity rest)) site, safe))
