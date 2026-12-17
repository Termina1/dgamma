module DGamma.R259ProduceRootCrossing

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.R240RootActivationPair
import DGamma.R259ActivationKind
import DGamma.R259ActivationFacts
import DGamma.R259RootCrossing
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r259ProduceRootCrossing : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, first, middle, last, final : SystemState name key value world error} ->
  (source : Transitions initial final) -> (front : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) -> (rest : Transitions last final) ->
  appendTransitions front (MoreTransitions left (MoreTransitions right rest)) = source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  (root : name) -> (component : Component key value world error) -> transitionAction left = OInsert root Root component ->
  R259ActivationKind (transitionAction right) (transitionTag right) -> Not (transitionActor right = root) ->
  (earlyEnd : SystemState name key value world error) ->
  checkedApplyAction @{nameEq} @{keyEq} (transitionAction right) first = Just (transitionTag right, earlyEnd) ->
  R259RootCrossing name key world error value protocol nameEq keyEq source front left right rest root
r259ProduceRootCrossing {name} {key} {world} {error} {value} protocol nameEq keyEq
    source front left right rest split bundle root component label kind distinct earlyEnd early =
  case r259ActivationFacts right kind Refl Refl of
    (activation, lifecycle) => produce activation lifecycle
  where
    0 produce : PaperActivationStep right -> isLifecycleAction (transitionAction right) = True ->
      R259RootCrossing name key world error value protocol nameEq keyEq source front left right rest root
    produce activation lifecycle = finish
      (r240RootOADiamond source front left right rest split bundle root component label activation distinct
        (Fired nameEq keyEq (transitionAction right) (transitionTag right) early)
        (AlignedStep (transitionAction right) (transitionTag right) early NoTransitions AlignedEnd) Refl Refl
        (fst (snd (o19SourcePairFacts nameEq keyEq protocol source front left right rest split bundle))))
      where
        0 finish : (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
          R259RootCrossing name key world error value protocol nameEq keyEq source front left right rest root
        finish diamond = MkR259RootCrossing kind activation distinct earlyEnd early diamond
          (adjacentSwapSuffixSpike nameEq keyEq protocol source front left right rest split bundle diamond
            (r240RootPairExternal left right root component label lifecycle diamond))
