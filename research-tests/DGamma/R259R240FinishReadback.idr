module DGamma.R259R240FinishReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R230SerialRootBegin
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R239PhysicalTail
import DGamma.R240OriginalRootBegin
import DGamma.R258RootCursor
import DGamma.R259RootCrossing
import DGamma.R259StepRefusal
import DGamma.R259StepAdvance
import DGamma.R259StepCursor
import DGamma.R259StepWhenLicensed
import DGamma.R259LicensedStepReadback
import DGamma.R259R240FinishLicense
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r259R240FinishReadback : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {initialEnd : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) initialEnd) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = [] ->
  UniqueRawNameInsertions name key world error value nameEq keyEq (r240OriginalWithTail input tail) ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail) root component
    (transitionCount (r239Front input)) (S (transitionCount (r239Front input))) ** step : R259StepAdvance packet **
    (the (end : SystemState name key value world error ** Transitions (sourceFirst input) end)
      (cursorFinal (rootCursor packet) ** cursorTrace (rootCursor packet)) =
      (replayedFinal (r240FirstSwap protocol nameEq keyEq owner actor root component input tail bundle) **
       swappedTrace (r240FirstSwap protocol nameEq keyEq owner actor root component input tail bundle)),
     r259StepCursor protocol nameEq keyEq root component packet = Right step,
     transitionAction (headEdge step) = LAdvance actor,
     transitionTag (headEdge step) = LFinishTag))
r259R240FinishReadback protocol nameEq keyEq owner actor root component input tail bundle empty unique =
  case r259R240FinishLicense protocol nameEq keyEq owner actor root component input tail bundle empty unique of
    (packet ** (exact, license)) => case r259StepWhenLicensed license of
      (step ** observed) => case r259LicensedStepReadback license step of
        (label, tag, _) => (packet ** step ** (exact, observed, label, tag))
