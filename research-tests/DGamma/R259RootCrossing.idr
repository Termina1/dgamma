module DGamma.R259RootCrossing

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R259ActivationKind
import Decidable.Equality

%default total
%unbound_implicits off

||| One result for this pair and its complete actual suffix; in particular
||| the checked early result uses the actual neighbor's request and tag.
public export
record R259RootCrossing
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error) (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, first, middle, last, final : SystemState name key value world error}
  (source : Transitions initial final) (front : Transitions initial first)
  (left : Transition first middle) (right : Transition middle last) (rest : Transitions last final)
  (root : name) where
  constructor MkR259RootCrossing
  adjacentKind : R259ActivationKind (transitionAction right) (transitionTag right)
  0 adjacentActivation : PaperActivationStep right
  0 adjacentDistinct : Not (transitionActor right = root)
  adjacentEarlyEnd : SystemState name key value world error
  0 adjacentEarlyChecked : checkedApplyAction @{nameEq} @{keyEq} (transitionAction right) first =
    Just (transitionTag right, adjacentEarlyEnd)
  adjacentDiamond : LocalRelationalDiamond name key world error value nameEq keyEq left right
  adjacentResult : AdjacentSwapResult name key world error value protocol nameEq keyEq source front left right rest adjacentDiamond
