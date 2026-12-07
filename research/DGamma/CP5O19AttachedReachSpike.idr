module DGamma.CP5O19AttachedReachSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19CartesianNumericSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19ExpandedWholeSpike
import DGamma.CP5O19ExpandedCoreReachSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ExpandedControlRowSpike
import DGamma.CP5O19OneSidedColumnsSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19WholeBlockSpike
import DGamma.CP5O19ExpandedAssemblySpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Choose the actual reached native edge at the unchanged *local* position
||| and authenticate its all-action origin at that exact source coordinate.
||| No equality of action values is used to locate an edge.
export
0 o19ReplayRelativeOccurrence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, sourceLast, targetLast, a, b, c, d : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {target : Transitions first targetLast} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  (sourcePrefix : Transitions first a) -> (sourcePart : Transitions a b) -> (sourceSuffix : Transitions b sourceLast) ->
  (targetPrefix : Transitions first c) -> (targetPart : Transitions c d) -> (targetSuffix : Transitions d targetLast) ->
  appendTransitions sourcePrefix (appendTransitions sourcePart sourceSuffix) = source ->
  appendTransitions targetPrefix (appendTransitions targetPart targetSuffix) = target ->
  transitionCount targetPart = transitionCount sourcePart ->
  ((index : Nat) -> LT index (transitionCount targetPart) ->
    o19SitesPull (o19CrossingSites chain) (transitionCount targetPrefix + index) = transitionCount sourcePrefix + index) ->
  {action : Action name key value world error} -> (old : LocatedActionOccurrence action sourcePart) ->
  (reached : LocatedActionOccurrence action targetPart ** locatedActionOrdinal reached = locatedActionOrdinal old)
o19ReplayRelativeOccurrence {source} {target} chain sourcePrefix sourcePart sourceSuffix targetPrefix targetPart targetSuffix
  sourceExact targetExact count positions {action} old =
  case o19SelectOrdinal targetPart (locatedActionOrdinal old)
    (replace {p = LT (locatedActionOrdinal old)} (sym count) (o19LocatedOrdinalBound old)) of
    MkO19OccurrenceAt reachedAction atTarget sameOrdinal =>
      case o19EmbedLocatedTagged source sourcePrefix sourcePart sourceSuffix sourceExact old of
        (sourceHit ** (sourceOrdinal, sourceTag)) =>
          case o19EmbedLocatedTagged target targetPrefix targetPart targetSuffix targetExact atTarget of
            (targetHit ** (targetOrdinal, targetTag)) =>
              finish atTarget sameOrdinal sourceHit targetHit
                (trans (o19FiniteSiteOrigin chain targetHit)
                  (trans (cong (o19SitesPull (o19CrossingSites chain)) targetOrdinal)
                    (trans (positions (locatedActionOrdinal atTarget) (o19LocatedOrdinalBound atTarget))
                      (trans (cong (transitionCount sourcePrefix +) sameOrdinal) (sym sourceOrdinal)))))
  where
    0 finish : {reachedAction : Action name key value world error} ->
      (atTarget : LocatedActionOccurrence reachedAction targetPart) -> locatedActionOrdinal atTarget = locatedActionOrdinal old ->
      (sourceHit : LocatedActionOccurrence action source) ->
      (targetHit : LocatedActionOccurrence reachedAction target) ->
      locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) targetHit) = locatedActionOrdinal sourceHit ->
      (reached : LocatedActionOccurrence action targetPart ** locatedActionOrdinal reached = locatedActionOrdinal old)
    finish atTarget sameOrdinal sourceHit targetHit ordinal =
      case o19SamePhysicalLabels
        (replace {p = \n => O19PhysicalAt (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) targetHit)) n source}
          ordinal (o19LocatedPhysical (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) targetHit)))
        (o19LocatedPhysical sourceHit) of
          (actions, _, _) => retag atTarget sameOrdinal
            (trans (sym (locatedAction (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) targetHit)))
              (trans actions (locatedAction sourceHit)))
      where
        0 retag : {a1 : Action name key value world error} ->
          (loc : LocatedActionOccurrence a1 targetPart) -> locatedActionOrdinal loc = locatedActionOrdinal old -> a1 = action ->
          (reached : LocatedActionOccurrence action targetPart ** locatedActionOrdinal reached = locatedActionOrdinal old)
        retag loc exact Refl = (loc ** exact)

||| Factor the exact full trace at the native edge of a segment occurrence;
||| the state in the result is that edge's own input, not a copied state.
export
0 o19FullOccurrenceCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, enter, exit, last : SystemState name key value world error} ->
  (global : Transitions first last) -> (earlier : Transitions first enter) ->
  (segment : Transitions enter exit) -> (later : Transitions exit last) ->
  appendTransitions earlier (appendTransitions segment later) = global ->
  {action : Action name key value world error} -> (local : LocatedActionOccurrence action segment) ->
  appendTransitions (appendTransitions earlier (beforeActionOccurrence local))
    (MoreTransitions (locatedTransition local) (appendTransitions (afterActionOccurrence local) later)) = global
o19FullOccurrenceCut global earlier segment later exact
  (MkLocatedActionOccurrence _ _ inside step rest _ cut) =
    trans (appendTransitionsAssociative earlier inside (MoreTransitions step (appendTransitions rest later)))
      (trans (cong (appendTransitions earlier)
        (trans (sym (appendTransitionsAssociative inside (MoreTransitions step rest) later))
          (cong (\serial => appendTransitions serial later) cut))) exact)
