module DGamma.CP5O19ExpandedControlControlSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionGenerationScan
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19AttachedTransportSpike
import DGamma.CP5O19OpeningPropagationSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Native early Retire at the exact previous foreign lookup. Unlike Remove,
||| Retire neither needs inactivity nor depends on the presence of children.
export
0 o19RetireAtExactSource :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (controlled : name) ->
  (first : SystemState name key value world error) -> (fiber : Fiber name key value world error) ->
  lookupFiber @{nameEq} controlled (registry first) = Just fiber ->
  registryWellFormed @{nameEq} @{keyEq} first = True ->
  CheckedEarlyApplication name key world error value nameEq keyEq first (ORetire controlled) ORetireTag
o19RetireAtExactSource nameEq keyEq controlled (MkSystemState ambient source) fiber found wellFormed =
  o19CheckObservedRawMove nameEq keyEq (ORetire controlled) ORetireTag (MkSystemState ambient source) wellFormed
    (MkRawActivationMove (MkSystemState ambient (replaceBinding @{nameEq} controlled (retireFiber fiber) source))
      (rewrite found in Refl))

||| Right Retire crosses ANY aligned foreign local update. The native later
||| success certifies its tag and fiber, and locality preserves that fiber.
export
0 o19RetireBeforeForeignEdge :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (controlled : name) ->
  {first, middle, last : SystemState name key value world error} ->
  (left : Transition first middle) -> (right : Transition middle last) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions left (MoreTransitions right NoTransitions)) ->
  transitionAction right = ORetire controlled ->
  Not (controlled = actionOwner (transitionAction left)) -> registryWellFormed @{nameEq} @{keyEq} first = True ->
  CheckedEarlyApplication name key world error value nameEq keyEq first (transitionAction right) (transitionTag right)
o19RetireBeforeForeignEdge {first} {middle = MkSystemState ambient source} {last} nameEq keyEq controlled _ _
  (AlignedStep leftAction leftTag leftChecked _ (AlignedStep rightAction rightTag rightChecked _ AlignedEnd))
  exact distinct wellFormed =
    case exact of
      Refl => case retireSuccessView nameEq keyEq controlled ambient source rightTag last
        (checkedActionProjects nameEq keyEq (ORetire controlled) (MkSystemState ambient source) last rightTag rightChecked) of
          MkRetireSuccessView fiber found =>
            o19RetireAtExactSource nameEq keyEq controlled first fiber
              (trans (sym (systemLocalUpdateForeign nameEq controlled (actionOwner leftAction) distinct first (MkSystemState ambient source)
                (applyActionLocalUpdate nameEq keyEq leftAction first (MkSystemState ambient source) leftTag
                  (checkedActionProjects nameEq keyEq leftAction first (MkSystemState ambient source) leftTag leftChecked)))) found)
              wellFormed

||| Native controls do not create a registration or need a yield witness.
export
0 o19ControlStepDiscipline :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) ->
  {controlled : name} -> (action : Action name key value world error) -> O19LocalControl controlled action ->
  {first, middle, last : SystemState name key value world error} ->
  (step : Transition first middle) -> (tail : Transitions middle last) ->
  transitionAction step = action -> RegistrationStepDiscipline protocol nameEq (transitionAction step) first tail
o19ControlStepDiscipline protocol nameEq _ LocalRetire step tail exact = rewrite exact in ()
o19ControlStepDiscipline protocol nameEq _ LocalRemove step tail exact = rewrite exact in ()

||| The actual early Retire and scanned untouched prefix supply O/O safety
||| on the same pair. Insertion-specific licensing is impossible, not assumed.
export
0 o19ControlRetireSafety :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, first, middle, last : SystemState name key value world error} ->
  (earlier : Transitions initial first) -> (left : Transition first middle) -> (right : Transition middle last) ->
  {leftName, rightName : name} -> {leftAction : Action name key value world error} ->
  O19LocalControl leftName leftAction -> transitionAction left = leftAction ->
  transitionAction right = ORetire rightName ->
  (early : CheckedEarlyApplication name key world error value nameEq keyEq first (transitionAction right) (transitionTag right)) ->
  (safety : OrchestrationSwapSafety name key world error value protocol nameEq keyEq left right **
    AlignedTransitions name key world error value nameEq keyEq (MoreTransitions (earlyRight safety) NoTransitions))
o19ControlRetireSafety {first} nameEq keyEq protocol earlier left right control leftExact retired early =
  fromPrefix (scanGenerations nameEq 0 [] earlier)
  where
    0 fromPrefix : (prefixScan : GenerationScanResult name key world error value nameEq 0 [] earlier) ->
      (safety : OrchestrationSwapSafety name key world error value protocol nameEq keyEq left right **
        AlignedTransitions name key world error value nameEq keyEq (MoreTransitions (earlyRight safety) NoTransitions))
    fromPrefix prefixScan =
      finish (scanGenerations nameEq (scanFinalOrdinal prefixScan) (scanFinalLive prefixScan) (MoreTransitions left (MoreTransitions right NoTransitions)))
      where
        0 finish : (pairScan : GenerationScanResult name key world error value nameEq (scanFinalOrdinal prefixScan) (scanFinalLive prefixScan) (MoreTransitions left (MoreTransitions right NoTransitions))) ->
          (safety : OrchestrationSwapSafety name key world error value protocol nameEq keyEq left right **
            AlignedTransitions name key world error value nameEq keyEq (MoreTransitions (earlyRight safety) NoTransitions))
        finish pairScan =
          (MkOrchestrationSwapSafety (earlyApplicationFinal early)
            (Fired {before = first} {afterState = earlyApplicationFinal early} nameEq keyEq
              (transitionAction right) (transitionTag right) (earlyApplicationChecked early)) Refl Refl
            (RegistrationDisciplineStep left (MoreTransitions right NoTransitions)
              (o19ControlStepDiscipline protocol nameEq leftAction control left (MoreTransitions right NoTransitions) leftExact)
              (RegistrationDisciplineStep right NoTransitions
                (o19ControlStepDiscipline protocol nameEq (ORetire rightName) LocalRetire right NoTransitions retired) RegistrationDisciplineEnd))
            (scanFinalOrdinal prefixScan) (scanFinalLive prefixScan) (scanFinalOrdinal pairScan) (scanFinalLive pairScan) (generationScan pairScan)
            (\child, other, parent, otherParent, component, otherComponent, inserted, _ =>
              void (o19ControlRejectsInsertion control child parent component (trans (sym leftExact) inserted)))
            (\child, owner, other, otherOwner, component, otherComponent, inserted, _ =>
              void (o19ControlRejectsInsertion control child (ChildOf owner) component (trans (sym leftExact) inserted))) **
            AlignedStep (transitionAction right) (transitionTag right) (earlyApplicationChecked early) NoTransitions AlignedEnd)

||| Real O/O replay: child Retire/Remove followed by distinct-owner Retire
||| (child or root). The left control is internal at both cuts. Root/root is
||| deliberately excluded by this local native parent premise.
export
0 o19ChildControlRetireReplay :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, first, middle, last, finalState : SystemState name key value world error} ->
  (source : Transitions initial finalState) -> (earlier : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) -> (later : Transitions last finalState) ->
  (appendTransitions earlier (MoreTransitions left (MoreTransitions right later)) = source) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  {leftName, rightName, leftParent : name} -> {leftAction : Action name key value world error} ->
  O19LocalControl leftName leftAction -> transitionAction left = leftAction -> transitionAction right = ORetire rightName ->
  Not (rightName = leftName) ->
  (leftFiber : Fiber name key value world error) ->
  lookupFiber @{nameEq} leftName (registry first) = Just leftFiber -> fiberParent leftFiber = ChildOf leftParent ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right **
    AdjacentSwapResult name key world error value protocol nameEq keyEq source earlier left right later diamond)
o19ChildControlRetireReplay nameEq keyEq protocol source earlier left right later decomposition bundle control leftExact retire distinct leftFiber leftFound parent =
  case o19SourcePairFacts nameEq keyEq protocol source earlier left right later decomposition bundle of
    (aligned, wellFormed, independent) =>
      case o19ControlRetireSafety nameEq keyEq protocol earlier left right control leftExact retire
        (o19RetireBeforeForeignEdge nameEq keyEq rightName left right aligned retire
          (\same => distinct (trans same (trans (cong actionOwner leftExact) (o19ControlOwner control)))) wellFormed) of
            (safety ** earlyAligned) =>
              seal aligned (orchestrationOrchestrationDiamondSpike nameEq keyEq protocol left right aligned
                (o19ControlOrchestration left control leftExact) (PaperRetireStep retire)
                (\same => distinct (trans (sym (trans (o19TransitionActorOwner right) (cong actionOwner retire)))
                  (trans (sym same) (trans (o19TransitionActorOwner left) (trans (cong actionOwner leftExact) (o19ControlOwner control))))))
                safety earlyAligned)
  where
    0 seal : AlignedTransitions name key world error value nameEq keyEq (MoreTransitions left (MoreTransitions right NoTransitions)) ->
      LocalRelationalDiamond name key world error value nameEq keyEq left right ->
      (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right **
        AdjacentSwapResult name key world error value protocol nameEq keyEq source earlier left right later diamond)
    seal aligned diamond =
      case o19AlignedControlSourceFiber nameEq keyEq rightName right
        (snd (alignedAppendSplit (MoreTransitions left NoTransitions) (MoreTransitions right NoTransitions) aligned)) LocalRetire retire of
        (rightFiber ** rightFound) =>
          case o19RightControlBeforeSwap nameEq keyEq rightName left right aligned diamond rightFiber rightFound
            (\same => distinct (trans same (trans (cong actionOwner leftExact) (o19ControlOwner control)))) of
            (rightEarly, rightMoved, rightTag) =>
              case o19LeftControlAfterSwap nameEq keyEq leftName left right diamond leftFiber leftFound
                (\same => distinct (sym (trans same (cong actionOwner retire)))) of
                (leftLate, leftMoved, leftTag) =>
                  (diamond ** adjacentSwapSuffixSpike nameEq keyEq protocol source earlier left right later decomposition bundle diamond
                    (SkipLeftInternal left (MoreTransitions right NoTransitions)
                      (o19ControlChildInternal nameEq left control leftExact leftFiber leftFound parent)
                      (o19MatchLocalControl nameEq LocalRetire right (movedRight diamond) retire (trans rightMoved retire)
                        rightFiber (fiberParent rightFiber) Refl rightFound rightEarly NoTransitions (MoreTransitions (movedLeft diamond) NoTransitions)
                        (SkipRightInternal (movedLeft diamond) NoTransitions
                          (o19ControlChildInternal nameEq (movedLeft diamond) control (trans leftMoved leftExact) leftFiber leftLate parent)
                          SameExternalOrchestrationEnd))))
