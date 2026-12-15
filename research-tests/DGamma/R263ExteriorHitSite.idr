module DGamma.R263ExteriorHitSite

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.R227EmptyRootSyntax
import DGamma.R239PhysicalTail
import DGamma.R240ActualOutcome
import DGamma.R262ExteriorViolation
import DGamma.R263EmbedMeasured
import Data.Nat

%default total
%unbound_implicits off

||| Expose the inspector's first obstruction as a measured site of the
||| same segment, including the actual rule and local ordinal bound.
public export
0 r263ExteriorHitSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  {owner : name} -> {first, final : SystemState name key value world error} ->
  {segment : Transitions first final} -> R262ExteriorViolation owner segment ->
  (at : Nat ** request : Action name key value world error ** tag : RuleTag **
    (R239MeasuredSite request tag at segment, LT at (transitionCount segment),
     isLifecycleAction request = True, actionOwner request = owner))
r263ExteriorHitSite (R262ExteriorHere edge rest life owned) =
  (Z ** transitionAction edge ** transitionTag edge **
    (r240MeasureLabelled (MoreTransitions edge rest) NoTransitions edge rest Refl Refl Refl Refl,
     LTESucc LTEZero, life, trans (sym (o19TransitionActorOwner edge)) owned))
r263ExteriorHitSite (R262ExteriorLater edge rest skip later) =
  case r263ExteriorHitSite later of
    (at ** request ** tag ** (site, bound, life, owned)) => (S at ** request ** tag **
      (r263EmbedMeasured (MoreTransitions edge rest) (MoreTransitions edge NoTransitions) rest NoTransitions
        (cong (MoreTransitions edge) (emptyRootRightIdentity rest)) site,
       LTESucc bound, life, owned))
