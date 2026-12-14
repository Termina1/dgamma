module DGamma.CP5L3R10ProjectedRelationalReplay

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R9CrossedReplayWord
import DGamma.CP5L3R9CrossedProjectedReplay
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5L3R10CheckedWordSite
import DGamma.CP5L3R10WordSite
import DGamma.CP5L3R10TerminalActionSites
import DGamma.CP5L3R10OriginalRootSites
import DGamma.CP5L3R10RootActionTag
import DGamma.CP5L3R10TerminalActionOrigin
import DGamma.CP5L3R10TerminalControlClass
import DGamma.CP5L3R10CanonicalProjectionRegistrations
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R10OriginalProjectionReplay
import DGamma.CP5L3R10LocateGeneratorEdge
import DGamma.CP5L3R10LiftLocatedGenerator
import DGamma.CP5L3R10NativeForwardMaps
import DGamma.CP5L3R10TerminalStageElimination
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Genuine relational replay from each original to its native terminal
||| projection. Actual-forward generators have the native root-edge origins
||| supplied by action replay; iterator origins cannot occur in this target.
||| This is not a replay of an assumed canonical schedule.
public export
0 l3r10ProjectedRelationalReplay : (side : Bool) ->
  RelationalReplayCorrespondence Nat Void Unit Void (const Unit)
    (DPair.fst (DPair.snd (l3r7FixtureReach side)))
    (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay True side)))
l3r10ProjectedRelationalReplay side = MkRelationalReplayCorrespondence
  (\actor, generator => DPair.fst (replay actor generator))
  (\keyEq, actor, generator => DPair.snd (replay actor generator) keyEq)
  (\actor, stage => void (l3r10TerminalStageElimination side actor stage))
  (\actor, stage, state => void (l3r10TerminalStageElimination side actor stage))
  where
    0 compareAt : {before, afterState, srcBefore, srcAfter : SystemState Nat Void (const Unit) Unit Void} ->
      {actor : Nat} ->
      (sourceEdge : Transition srcBefore srcAfter) -> (targetEdge : Transition before afterState) ->
      (nativeOrigin : TraceEffectGenerator Nat Void Unit Void (const Unit) actor
        (DPair.fst (DPair.snd (l3r7FixtureReach side)))) ->
      (0 mapped : (state : EffectState Nat Void (const Unit) Unit) ->
        traceGeneratorMap nativeOrigin state = partialEffectMap sourceEdge state) ->
      (keyEq : DecEq Void) ->
      PartialMapsRelated (EffectStateEquivalence keyEq) (traceGeneratorMap nativeOrigin) (partialEffectMap targetEdge)
    compareAt sourceEdge targetEdge nativeOrigin mapped keyEq {x} {y} related =
      rewrite mapped x in l3r10NativeForwardMaps keyEq sourceEdge targetEdge {x} {y} related

    0 liftFrom : {before, afterState : SystemState Nat Void (const Unit) Unit Void} ->
      (actor : Nat) -> (targetEdge : Transition before afterState) ->
      (0 owner : actionOwner (transitionAction targetEdge) = actor) ->
      LocatedActionOccurrence (transitionAction targetEdge) (DPair.fst (DPair.snd (l3r7FixtureReach side))) ->
      (nativeOrigin : TraceEffectGenerator Nat Void Unit Void (const Unit) actor
        (DPair.fst (DPair.snd (l3r7FixtureReach side))) **
        (keyEq : DecEq Void) ->
        PartialMapsRelated (EffectStateEquivalence keyEq) (traceGeneratorMap nativeOrigin) (partialEffectMap targetEdge))
    liftFrom actor targetEdge owner located = case l3r10LiftLocatedGenerator actor located owner of
      (nativeOrigin ** mapped) => (nativeOrigin ** compareAt (locatedTransition located) targetEdge nativeOrigin mapped)

    0 replay : (actor : Nat) ->
      (target : TraceEffectGenerator Nat Void Unit Void (const Unit) actor
        (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay True side)))) ->
      (origin : TraceEffectGenerator Nat Void Unit Void (const Unit) actor
        (DPair.fst (DPair.snd (l3r7FixtureReach side))) **
        (keyEq : DecEq Void) ->
        PartialMapsRelated (EffectStateEquivalence keyEq) (traceGeneratorMap origin) (traceGeneratorMap target))
    replay actor (ActualForwardGenerator before afterState nameEq keyEq action tag checked occurs owner) =
      case l3r10LocateGeneratorEdge (Fired {before} {afterState} nameEq keyEq action tag checked)
        (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay True side))) occurs of
        (terminal ** _) => liftFrom actor (Fired {before} {afterState} nameEq keyEq action tag checked) owner
          (replayActionOrigin (l3r10OriginalProjectionReplay side) terminal)
    replay actor (IteratorForwardGenerator stage) = void (l3r10TerminalStageElimination side actor stage)
    replay actor (IteratorYieldedGenerator stage state) = void (l3r10TerminalStageElimination side actor stage)
