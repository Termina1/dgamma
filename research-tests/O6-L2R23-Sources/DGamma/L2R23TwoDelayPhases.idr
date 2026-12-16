module DGamma.L2R23TwoDelayPhases

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.L2R5Extensional
import DGamma.L2R5ExtensionalRetire
import DGamma.L2R5RootCatalog
import DGamma.L2R6Phase
import DGamma.L2R6ForcedScan
import DGamma.L2R8NativeWords
import DGamma.L2R18NativePassage
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireScans
import DGamma.L2R21Group
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23GroupPassage
import DGamma.L2R23TwoDelay
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Complete forcedness/phase family at an arbitrary actually produced
||| cursor of the same-prefix two-delay schedule.
export
0 twoDelayCursorPhases : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {seed, second, third, owner : name} ->
  {seedComp, secondComp, thirdComp : Component key value world error} -> {p, q, r : Nat} ->
  {initial, boundary, first : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke owner seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  (0 skipSecond : (b : Nat) -> scanReleaseOrdinals ne ke secondComp 0 b base = []) ->
  (0 skipThird : (b : Nat) -> scanReleaseOrdinals ne ke thirdComp 0 b base = []) ->
  (run : TwoBirthRun name key world error value ne ke second third owner secondComp thirdComp p q r first) ->
  RetireSchedulePhaseFamily ne ke
    (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp} base seedCheck (twoRunObservation base skipSecond skipThird run))
twoDelayCursorPhases {ne} {ke} {seed} {seedComp} base ready seedCheck skipSecond skipThird run entry member _ =
  snd (arbitraryGroupPhases {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp}
    base ready seedCheck (twoRunObservation base skipSecond skipThird run) entry member)

||| Reassociate the immutable seed onto the same already produced native
||| step at any cursor. No availability/certificate projections are equated.
export
0 frameAtCommonSeed : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {second, third, owner : name} ->
  {secondComp, thirdComp : Component key value world error} -> {p, q, r, p', q', r' : Nat} ->
  {initial, boundary, first : SystemState name key value world error} ->
  (history : Transitions initial boundary) -> (seed : Transition boundary first) ->
  (left : TwoBirthRun name key world error value ne ke second third owner secondComp thirdComp p q r first) ->
  (step : TwoRunStep name key world error value ne ke second third owner secondComp thirdComp p' q' r'
    (appendTransitions history (MoreTransitions seed NoTransitions))
    (appendTransitions (appendTransitions history (MoreTransitions seed NoTransitions)) (twoRunTrace left))) ->
  (NativeRootPassage name key world error value
    (appendTransitions history (MoreTransitions seed (twoRunTrace left)))
    (appendTransitions history (MoreTransitions seed (twoRunTrace (nextRun step)))),
   SameExternalOrchestration ne
    (appendTransitions history (MoreTransitions seed (twoRunTrace left)))
    (appendTransitions history (MoreTransitions seed (twoRunTrace (nextRun step)))))
frameAtCommonSeed history seed left step = alignNativeMotion
  (appendTransitionsAssociative history (MoreTransitions seed NoTransitions) (twoRunTrace left))
  (appendTransitionsAssociative history (MoreTransitions seed NoTransitions) (twoRunTrace (nextRun step)))
  (nextPassage step, nextExternal step)

||| Compose witnesses on the actual native path, rather than reducing a
||| literal full-trace decision procedure or assuming external equality.
export
0 twoDelayTerminalAgreement : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {second, third, owner : name} ->
  {secondComp, thirdComp : Component key value world error} ->
  {initial, first : SystemState name key value world error} ->
  {pre : Transitions initial first} ->
  {source : TwoBirthRun name key world error value ne ke second third owner secondComp thirdComp 1 1 0 first} ->
  (moves : TwoDelayPath name key world error value ne ke second third owner secondComp thirdComp pre source) ->
  (SameExternalOrchestration ne (appendTransitions pre (twoRunTrace source))
     (appendTransitions pre (twoRunTrace (nextRun (moveThirdAgain moves)))),
   RegistryExtensional name key world error value ne (runEnd source) (runEnd (nextRun (moveThirdAgain moves))))
twoDelayTerminalAgreement {ne} (MkTwoDelayPath one two three) =
  (sameExternalOrchestrationTransitiveSpike ne (nextExternal one)
    (sameExternalOrchestrationTransitiveSpike ne (nextExternal two) (nextExternal three)),
   extensionalTransitive (nextEndpoint one) (extensionalTransitive (nextEndpoint two) (nextEndpoint three)))
