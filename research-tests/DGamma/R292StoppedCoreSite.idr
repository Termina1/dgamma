module DGamma.R292StoppedCoreSite

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R278ExactOccurrenceSplit
import DGamma.R279BodyOrchestrationAt
import DGamma.R285StoredOrdinal
import DGamma.R290NativeRoleAt

%default total
%unbound_implicits off

||| Site facts about a measured original/reached hit, independent of the
||| attempt sum or its elimination. The stop's three scalar coordinates
||| and native source decomposition are not chosen anew.
public export
record R292StoppedCoreSite
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error}
  {nameEq : DecEq name} {keyEq : DecEq key} {owner : name}
  {first, final : SystemState name key value world error} {source : Transitions first final}
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source)
  {request : Action name key value world error}
  (hit : LocatedActionOccurrence request (cursorTrace prior))
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source)
  (rightRole : R279BodyOrchestrationAt block (locatedTransition
    (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit)))
  (offset, spent, unused : Nat) where
  constructor MkR292StoppedCoreSite
  0 stopCharge : spent + S unused = actorBlockTransitionCount block
  0 offsetIsSpent : offset = spent
  0 offsetPositive : LT Z offset
  0 offsetInBlock : LT offset (actorBlockTransitionCount block)
  0 offsetStoredAt : transitionCount (traceBeforeBlock block) + offset = r285StoredOrdinal prior hit
  0 reachedNotPaper : Not (PaperActivationStep (locatedTransition hit))
  0 sourceNative : R290NativeRoleAt (orchestrationOrigin rightRole)
  coreSlot : Nat
  0 slotIsFirstUnspent : S coreSlot = spent
  0 slotInCore : LT coreSlot (transitionCount (originalCore rightRole))
  0 slotStoredAt : transitionCount (traceBeforeBlock block) + S coreSlot = r285StoredOrdinal prior hit
  0 sourceNonlife : isLifecycleAction (transitionAction (locatedTransition
    (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit))) = False
  0 coreIncidence : OccursIn (locatedTransition
    (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit)) (originalCore rightRole)
  0 coreIncidenceRank : transitionCount (DPair.fst (r278ExactOccurrenceSplit (locatedTransition
    (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit))
    (originalCore rightRole) coreIncidence)) = coreSlot
