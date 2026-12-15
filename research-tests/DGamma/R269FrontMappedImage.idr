module DGamma.R269FrontMappedImage

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R264LocatedHead
import DGamma.R267MappedCell
import DGamma.R269Sweep
import DGamma.R269SweepSuffixImage

%default total
%unbound_implicits off

||| Use the mapped native head of the original segment, not a purported
||| target root placement or the minimum label-matching image.
public export
0 r269FrontMappedImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, start, next, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {lo, hi : Nat} -> R269Sweep lo hi chain -> (front : Transitions initial start) -> LT hi (transitionCount front) ->
  {request : Action name key value world error} -> {edge : Transition start next} -> {rest : Transitions next end} ->
  {0 label : transitionAction edge = request} ->
  (mapped : R267MappedCell chain (transitionCount front) (r264LocatedHead edge rest label)) ->
  locatedActionOrdinal (mappedHit mapped) = transitionCount front
r269FrontMappedImage sweep front outside mapped = r269SweepSuffixImage sweep (mappedHit mapped)
  (transitionCount front) outside (trans (mappedOrigin mapped) (plusZeroRightNeutral (transitionCount front)))
