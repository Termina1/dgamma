module DGamma.R259R240FinishLicense

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R230SerialRootBegin
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R240OriginalRootBegin
import DGamma.R240SealedHead
import DGamma.R240FinishAtReturnedCut
import DGamma.R258RootCursor
import DGamma.R259ActivationKind
import DGamma.R259HeadLicense
import DGamma.R259LicenseNativeFirst
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the original R240 producer. The observed head of its sealed
||| return has its own Finish tag and separately checked earlier license.
public export
0 r259R240FinishLicense : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {initialEnd : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) initialEnd) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = [] ->
  UniqueRawNameInsertions name key world error value nameEq keyEq (r240OriginalWithTail input tail) ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail) root component
    (transitionCount (r239Front input)) (S (transitionCount (r239Front input))) **
    (the (end : SystemState name key value world error ** Transitions (sourceFirst input) end)
      (cursorFinal (rootCursor packet) ** cursorTrace (rootCursor packet)) =
      (replayedFinal (r240FirstSwap protocol nameEq keyEq owner actor root component input tail bundle) **
       swappedTrace (r240FirstSwap protocol nameEq keyEq owner actor root component input tail bundle)),
     R259HeadLicense packet (LAdvance actor) LFinishTag))
r259R240FinishLicense {name} {key} {world} {error} {value} protocol nameEq keyEq owner actor root component input tail bundle empty unique =
  observe (r240BeginDiamond protocol nameEq keyEq owner actor root component input tail bundle)
    (r240FirstSwap protocol nameEq keyEq owner actor root component input tail bundle)
  where
    0 observe :
      (d1 : LocalRelationalDiamond name key world error value nameEq keyEq (r240SourceRoot input) (beginTransition (sourceOpening input))) ->
      (n1 : AdjacentSwapResult name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)
        (r239Front input) (r240SourceRoot input) (beginTransition (sourceOpening input)) (r240SourceSuffix input tail) d1) ->
      (packet : R258RootCursor name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail) root component
        (transitionCount (r239Front input)) (S (transitionCount (r239Front input))) **
        (the (end : SystemState name key value world error ** Transitions (sourceFirst input) end)
          (cursorFinal (rootCursor packet) ** cursorTrace (rootCursor packet)) = (replayedFinal n1 ** swappedTrace n1),
         R259HeadLicense packet (LAdvance actor) LFinishTag))
    observe d1 n1 = finish
      (r240SealedHead nameEq keyEq (Fired nameEq keyEq (LAdvance actor) LFinishTag (sourceFinish input))
        tail (replayedSuffix n1) (sealedSuffixReplay n1))
      (r240FinishBeforeMovedRoot nameEq keyEq owner actor root component input d1 empty)
      where
        0 finish : (view : R240SuffixHead (replayedSuffix n1) (LAdvance actor)) ->
          (opened : (checkedEnd : SystemState name key value world error **
            checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) (swappedMiddle d1) = Just (LFinishTag, checkedEnd))) ->
          (packet : R258RootCursor name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail) root component
            (transitionCount (r239Front input)) (S (transitionCount (r239Front input))) **
            (the (end : SystemState name key value world error ** Transitions (sourceFirst input) end)
              (cursorFinal (rootCursor packet) ** cursorTrace (rootCursor packet)) = (replayedFinal n1 ** swappedTrace n1),
             R259HeadLicense packet (LAdvance actor) LFinishTag))
        finish view (earlyEnd ** earlyChecked) = r259LicenseNativeFirst {root} {component} (r240OriginalWithTail input tail) (r239Front input)
          (r240SourceRoot input) (beginTransition (sourceOpening input)) (r240SourceSuffix input tail) d1 n1 Refl Refl
          (PaperBeginStep Refl Refl) unique view
          (r240SealedHeadTag (r240OriginalWithTail input tail) (r239Front input) (r240SourceRoot input)
            (beginTransition (sourceOpening input)) (Fired nameEq keyEq (LAdvance actor) LFinishTag (sourceFinish input))
            tail d1 n1 view)
          (R259Finish actor) (\same => foreignToRoot input
            (trans (sym (trans (o19TransitionActorOwner (suffixHead view)) (cong actionOwner (suffixAction view)))) same))
          earlyEnd earlyChecked
