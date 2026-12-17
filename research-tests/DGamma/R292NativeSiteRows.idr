module DGamma.R292NativeSiteRows

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R264ControlRow
import DGamma.R264RegistrationRow

%default total
%unbound_implicits off

||| Native row readback on the particular reached cut and its own
||| pullback. The control case equates only the static component, not
||| complete rows, phases, or system states.
public export
record R292NativeSiteRows
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error}
  {nameEq : DecEq name} {keyEq : DecEq key}
  {first, final : SystemState name key value world error} {source : Transitions first final}
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source)
  {request : Action name key value world error}
  (hit : LocatedActionOccurrence request (cursorTrace prior))
  (owner : name) where
  constructor MkR292NativeSiteRows
  0 reachedOrchestration : PaperOrchestrationStep (locatedTransition hit)
  0 pairedNativeRows : Either
    (child : name ** component : Component key value world error **
      (R264RegistrationRow nameEq keyEq child (ChildOf owner) component (locatedTransition
        (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit)),
       R264RegistrationRow nameEq keyEq child (ChildOf owner) component (locatedTransition hit)))
    (child : name ** action : Action name key value world error ** kind : O19LocalControl child action **
      sourceRow : R264ControlRow nameEq keyEq (ChildOf owner) child kind (locatedTransition
        (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit)) **
      reachedRow : R264ControlRow nameEq keyEq (ChildOf owner) child kind (locatedTransition hit) **
      fiberComponent (controlFiber reachedRow) = fiberComponent (controlFiber sourceRow))
