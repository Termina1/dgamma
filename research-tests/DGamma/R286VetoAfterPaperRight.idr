module DGamma.R286VetoAfterPaperRight

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import DGamma.R264ControlRow
import DGamma.R281ReachedLeftRefusal
import DGamma.R281ReachedOARefusal
import DGamma.R286PaperRightGuard

%default total
%unbound_implicits off

||| At an actual adjacent pair whose right is an owned paper activation,
||| the native refusal payload has only left-birth, wrong-parent or alias
||| residue. Retain the exact constructor of the supplied native refusal.
public export
0 r286VetoAfterPaperRight :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {rightOwner : name} ->
  {first, final : SystemState name key value world error} -> {tape : Transitions first final} ->
  {leftAction, rightAction : Action name key value world error} ->
  (left : LocatedActionOccurrence leftAction tape) -> (right : LocatedActionOccurrence rightAction tape) ->
  locatedActionOrdinal right = S (locatedActionOrdinal left) ->
  PaperActivationStep (locatedTransition right) -> transitionActor (locatedTransition right) = rightOwner ->
  (veto : R281ReachedOARefusal nameEq keyEq left right rightOwner) ->
  (reason : Either (R281ReachedLeftRefusal nameEq keyEq (locatedTransition left))
      (controlled : name ** action : Action name key value world error ** control : O19LocalControl controlled action **
        parent : Parent name ** (R264ControlRow nameEq keyEq parent controlled control (locatedTransition left),
          controlled = transitionActor (locatedTransition right))) ** veto = Right (Right reason))
r286VetoAfterPaperRight _ _ adjacent _ _ (Left apart) = void (apart (sym adjacent))
r286VetoAfterPaperRight {nameEq} {rightOwner} _ right _ paper owns (Right (Left failed)) =
  void (fst (r286PaperRightGuard nameEq rightOwner (locatedTransition right) paper owns) failed)
r286VetoAfterPaperRight _ _ _ _ _ (Right (Right local)) = (local ** Refl)
