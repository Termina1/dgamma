module DGamma.CP5O19OneSidedRootRowSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19CartesianWordRowSpike
import DGamma.CP5O19CartesianInsertionSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19ActivationInsertionRowSpike
import DGamma.CP5O19MixedRowDispatcherSpike
import DGamma.CP5O19ExpandedControlRowSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Native local crossing, not a phase classifier. In the actual A/O
||| producer a root insertion has no child licensor. Name separation is
||| supplied here only for this local crossing; selection below obtains it
||| from the genuine original birth, not the current action value alone.
export
0 o19ActivationRootInsertReplay :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  (root : name) -> (component : Component key value world error) ->
  {initial, first, middle, last, finalState : SystemState name key value world error} ->
  (source : Transitions initial finalState) -> (earlier : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) ->
  (later : Transitions last finalState) ->
  (appendTransitions earlier (MoreTransitions left (MoreTransitions right later)) = source) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  PaperActivationStep left -> transitionAction right = OInsert root Root component ->
  Not (root = transitionActor left) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right **
   AdjacentSwapResult name key world error value protocol nameEq keyEq source earlier left right later diamond)
o19ActivationRootInsertReplay nameEq keyEq protocol root component source earlier left right later
  exact premises activation inserted foreignRoot =
  o19ActivationInsertReplay nameEq keyEq protocol root Root component source earlier left right later
    exact premises activation inserted foreignRoot (\licensor, parent => case parent of _ impossible)
