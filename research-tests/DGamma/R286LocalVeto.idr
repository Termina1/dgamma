module DGamma.R286LocalVeto

import Data.Either
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import DGamma.R264ControlRow
import DGamma.R279BodyOrchestrationAt
import DGamma.R281ReachedLeftRefusal
import DGamma.R281ReachedOARefusal
import DGamma.R284CertifiedOA
import DGamma.R285PendingLeft
import DGamma.R285PhysicalAttempt
import DGamma.R285StoredOrdinal
import DGamma.R285TryPhysical

%default total
%unbound_implicits off

||| The first non-sealing physical observation, at its literal original
||| right offset. Keep the actual native refusal and observation; neither
||| physical end, range rejection, nor a noncontact verdict inhabits it.
public export
record R286LocalVeto
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error}
  {nameEq : DecEq name} {keyEq : DecEq key} {leftOwner, rightOwner : name}
  {first, sourceLast, l0, l1 : SystemState name key value world error}
  {source : Transitions first sourceLast}
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source}
  {leftCell : Transition l0 l1}
  (role : R279BodyOrchestrationAt leftBlock leftCell)
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source)
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source)
  (pending : R285PendingLeft prior role) (spent : Nat) where
  constructor MkR286LocalVeto
  vetoAction : Action name key value world error
  vetoRight : LocatedActionOccurrence vetoAction (cursorTrace prior)
  vetoAdjacent : locatedActionOrdinal vetoRight = S (locatedActionOrdinal (pendingHit pending))
  vetoOffset : Nat
  0 vetoOffsetExact : vetoOffset = spent
  vetoBound : LT vetoOffset (actorBlockTransitionCount rightBlock)
  vetoOrigin : transitionCount (traceBeforeBlock rightBlock) + vetoOffset = r285StoredOrdinal prior vetoRight
  vetoReason : R281ReachedOARefusal nameEq keyEq (pendingHit pending) vetoRight rightOwner
  0 vetoIsLocal : isRight vetoReason = True
  0 vetoObserved : r285TryPhysical prior role pending rightBlock =
    Right (vetoAction ** vetoRight ** (vetoAdjacent, Right (vetoOffset ** (vetoBound, vetoOrigin, Left vetoReason))))
