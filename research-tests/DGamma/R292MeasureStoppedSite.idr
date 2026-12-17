module DGamma.R292MeasureStoppedSite

import Data.List
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R279BodyOrchestrationAt
import DGamma.R285StoredOrdinal
import DGamma.R288OriginalPaperAt
import DGamma.R290NativeRoleAt
import DGamma.R292FirstUnspentCore
import DGamma.R292NativeRoleNonlife
import DGamma.R292StoppedCoreSite

%default total
%unbound_implicits off

||| Site consumer for the fields of the already refined R290 stop. No
||| outer attempt or outcome is matched, and the supplied reached hit
||| determines exactly which original physical path is localized.
public export
0 r292MeasureStoppedSite :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {owner : name} ->
  {first, final : SystemState name key value world error} -> {source : Transitions first final} ->
  AlignedTransitions name key world error value nameEq keyEq source ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request (cursorTrace prior)) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  (rightRole : R279BodyOrchestrationAt block (locatedTransition
    (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit))) ->
  (offset, spent, unused : Nat) -> spent + S unused = actorBlockTransitionCount block ->
  All (R288OriginalPaperAt block) (iterateN spent S (transitionCount (traceBeforeBlock block))) ->
  offset = spent -> LT Z offset -> LT offset (actorBlockTransitionCount block) ->
  transitionCount (traceBeforeBlock block) + offset = r285StoredOrdinal prior hit ->
  Not (PaperActivationStep (locatedTransition hit)) -> R290NativeRoleAt (orchestrationOrigin rightRole) ->
  R292StoppedCoreSite prior hit block rightRole offset spent unused
r292MeasureStoppedSite nameEq keyEq aligned prior hit block rightRole offset spent unused charged
    roster measured positive bounded originAt notPaper native =
  case r292FirstUnspentCore nameEq keyEq block aligned (originalCore rightRole) (originalBundle rightRole)
      (originalBodyExact rightRole) (originalBundleGrammar rightRole) spent unused charged roster original
      (trans (cong (transitionCount (traceBeforeBlock block) +) (sym measured)) originAt) nonlife of
    (slot ** (atSpent, inside, at, (member ** rank))) =>
      MkR292StoppedCoreSite charged measured positive bounded originAt notPaper native slot atSpent inside at nonlife member rank
  where
    0 original : LocatedActionOccurrence request source
    original = replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit

    0 nonlife : isLifecycleAction (transitionAction (locatedTransition original)) = False
    nonlife = r292NativeRoleNonlife {origin = orchestrationOrigin rightRole} native
