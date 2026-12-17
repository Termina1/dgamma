module DGamma.R271ReadWindowAvailability

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R262NativeWord
import DGamma.R268ImageRibbon
import DGamma.R268NativeCut
import DGamma.R268ReadWord
import DGamma.R268RibbonWord
import DGamma.R270AlignedImageWindow
import DGamma.R270OwnerImageRead
import DGamma.R271AvailableWord
import DGamma.R271ReadAvailableWord

%default total
%unbound_implicits off

||| Read cut availability even if forcing cannot be re-established.
||| Every checked cut lies in the actual R270 image segment.
public export
0 r271ReadWindowAvailability : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {target : Transitions initial final} ->
  AlignedTransitions name key world error value nameEq keyEq target ->
  {at : Nat} -> (outer : R268NativeCut target at) -> {ownerWord : List (Action name key value world error, RuleTag)} ->
  (ownerRead : R268ReadWord (cutBack outer) ownerWord) -> {points : List Nat} ->
  (ribbon : R268ImageRibbon target points) -> (window : R270OwnerImageRead outer ownerRead ribbon) ->
  R271AvailableWord nameEq keyEq (readWord (imageRead window))
r271ReadWindowAvailability {nameEq} {keyEq} aligned outer ownerRead ribbon window =
  r271ReadAvailableWord nameEq keyEq (r270AlignedImageWindow aligned outer ownerRead window) (readWord (imageRead window))
