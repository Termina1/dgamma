module DGamma.R253InspectKeylessGrammar

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R224LegacySyntax
import DGamma.R227EmptyRootSyntax
import DGamma.R253ControlFreeCore
import DGamma.R253KeylessForcedBundle
import DGamma.R253SegmentOccurrence
import Data.Nat

%default total
%unbound_implicits off

||| Inspect one actual control-free body in the keyless fixture. It is
||| semantically legacy, but an empty forced wrapper still yields a real
||| False for the existing R248 syntax, not an accepted old decision.
public export
0 r253InspectKeylessGrammar :
  {actor : Nat} -> {initial, final : SystemState Nat R45Key R45Value Unit String} ->
  {body : Transitions initial final} -> (grammar : ActorLifecycleOnly r45NameEq actor body) ->
  ((child : Nat) -> Not (LocatedActionOccurrence (ORetire child) body)) ->
  ((child : Nat) -> Not (LocatedActionOccurrence (ORemove child) body)) ->
  (LegacyActorOnly actor body, Either (legacyBodySyntax grammar = True)
    (legacyBodySyntax grammar = False, legacyEmptyWrapperSyntax grammar = True))
r253InspectKeylessGrammar (ActorWithoutForcedRoots core only) noRetire noRemove =
  (legacyCoreFromSyntax only (r253ControlFreeCore only noRetire noRemove),
   Left (r253ControlFreeCore only noRetire noRemove))
r253InspectKeylessGrammar {actor} {initial} {final} (ActorWithForcedRoots core only bundle force) noRetire noRemove =
  wrapped core only bundle force noRetire noRemove
  where
    0 wrapped : {coreEnd : SystemState Nat R45Key R45Value Unit String} ->
      (spine : Transitions initial coreEnd) -> (items : ActorLifecycleCore r45NameEq actor spine) ->
      (attached : Transitions coreEnd final) ->
      (forced : OrderedForcedRootBundle r45NameEq actor spine [] attached) ->
      ((child : Nat) -> Not (LocatedActionOccurrence (ORetire child) (appendTransitions spine attached))) ->
      ((child : Nat) -> Not (LocatedActionOccurrence (ORemove child) (appendTransitions spine attached))) ->
      (LegacyActorOnly actor (appendTransitions spine attached),
       Either (legacyBodySyntax (ActorWithForcedRoots spine items attached forced) = True)
        (legacyBodySyntax (ActorWithForcedRoots spine items attached forced) = False,
         legacyEmptyWrapperSyntax (ActorWithForcedRoots spine items attached forced) = True))
    wrapped spine items NoTransitions forced noR noM = mark (r253ControlFreeCore items
      (\child, hit => noR child (r253SegmentOccurrence NoTransitions spine NoTransitions Refl hit))
      (\child, hit => noM child (r253SegmentOccurrence NoTransitions spine NoTransitions Refl hit)))
      where
        0 mark : legacyCoreSyntax items = True ->
          (LegacyActorOnly actor (appendTransitions spine NoTransitions),
           Either (legacyBodySyntax (ActorWithForcedRoots spine items NoTransitions forced) = True)
            (legacyBodySyntax (ActorWithForcedRoots spine items NoTransitions forced) = False,
             legacyEmptyWrapperSyntax (ActorWithForcedRoots spine items NoTransitions forced) = True))
        mark corePassed = (legacyFromEmptyWrapperSyntax (ActorWithForcedRoots spine items NoTransitions forced) corePassed,
          Right (Refl, corePassed))
    wrapped spine items (MoreTransitions edge rest) forced noR noM =
      void (uninhabited (r253KeylessForcedBundle forced))
