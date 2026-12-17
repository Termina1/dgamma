module DGamma.R259R258NativeEndRefusal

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
import DGamma.R240SealedHead
import DGamma.R240RootFinishChain
import DGamma.R258RootCursor
import DGamma.R258RootCursorPair
import DGamma.R258R240RootStages
import DGamma.R259StepRefusal
import DGamma.R259StepAdvance
import DGamma.R259StepCursor
import DGamma.R259EmptyCursorRefusal
import DGamma.R259LastSiteHasNoTail
import DGamma.R259R240SecondCount
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual second cursor retains the two genuine producer nodes. Its
||| root is last when the original family has no arbitrary continuation.
public export
0 r259R258NativeEndRefusal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input NoTransitions)) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq (r240OriginalWithTail input NoTransitions)) ->
  (noTail : transitionCount (afterActionOccurrence (actualOccurrence (rootSite (afterFinish
    (r258R240RootStages protocol nameEq keyEq owner actor root component input NoTransitions bundle empty unique))))) = 0 **
    r259StepCursor protocol nameEq keyEq root component (afterFinish
      (r258R240RootStages protocol nameEq keyEq owner actor root component input NoTransitions bundle empty unique)) = Left (R259AtEnd noTail))
r259R258NativeEndRefusal {name} {key} {world} {error} {value} protocol nameEq keyEq owner actor root component input bundle empty unique =
  onSecond (r258R240RootStages protocol nameEq keyEq owner actor root component input NoTransitions bundle empty unique)
    (r259R240SecondCount protocol nameEq keyEq owner actor root component input bundle empty)
  where
    0 tapeCount : (end : SystemState name key value world error ** Transitions (sourceFirst input) end) -> Nat
    tapeCount (_ ** tape) = transitionCount tape

    0 onSecond : {firstEnd, secondEnd : SystemState name key value world error} ->
      {firstTape : Transitions (sourceFirst input) firstEnd} -> {secondTape : Transitions (sourceFirst input) secondEnd} ->
      (stages : R258RootCursorPair name key world error value protocol nameEq keyEq (r240OriginalWithTail input NoTransitions)
        firstTape secondTape root component (transitionCount (r239Front input))) ->
      transitionCount secondTape = S (S (S (transitionCount (r239Front input)))) ->
      (noTail : transitionCount (afterActionOccurrence (actualOccurrence (rootSite (afterFinish stages)))) = 0 **
        r259StepCursor protocol nameEq keyEq root component (afterFinish stages) = Left (R259AtEnd noTail))
    onSecond stages whole = witness (r259LastSiteHasNoTail (cursorTrace (rootCursor (afterFinish stages))) (rootSite (afterFinish stages))
      (trans (cong tapeCount (secondTapeExact stages)) whole))
      where
        0 witness : (noTail : transitionCount (afterActionOccurrence (actualOccurrence (rootSite (afterFinish stages)))) = 0) ->
          (observed : transitionCount (afterActionOccurrence (actualOccurrence (rootSite (afterFinish stages)))) = 0 **
            r259StepCursor protocol nameEq keyEq root component (afterFinish stages) = Left (R259AtEnd observed))
        witness noTail = (noTail ** r259EmptyCursorRefusal (afterFinish stages) noTail)
