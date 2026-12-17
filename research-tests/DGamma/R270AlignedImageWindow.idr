module DGamma.R270AlignedImageWindow

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R268ImageRibbon
import DGamma.R268NativeCut
import DGamma.R268ReadWord
import DGamma.R268RibbonWord
import DGamma.R269AlignedSegment
import DGamma.R270OwnerImageRead

%default total
%unbound_implicits off

||| Slice the existing target alignment at exactly the native window
||| produced by the join. This is not a new successful replay premise.
public export
0 r270AlignedImageWindow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  {at : Nat} -> (outer : R268NativeCut tape at) -> {ownerWord : List (Action name key value world error, RuleTag)} ->
  (ownerRead : R268ReadWord (cutBack outer) ownerWord) -> {points : List Nat} -> {ribbon : R268ImageRibbon tape points} ->
  (window : R270OwnerImageRead outer ownerRead ribbon) ->
  AlignedTransitions name key world error value nameEq keyEq (cutFront (readSplit (imageRead window)))
r270AlignedImageWindow aligned outer ownerRead window =
  r269AlignedSegment (appendTransitions (cutFront outer) (cutFront (readSplit ownerRead)))
    (cutFront (readSplit (imageRead window))) (cutBack (readSplit (imageRead window)))
    (trans (cong (appendTransitions (appendTransitions (cutFront outer) (cutFront (readSplit ownerRead))))
      (cutExact (readSplit (imageRead window))))
      (trans (appendTransitionsAssociative (cutFront outer) (cutFront (readSplit ownerRead)) (cutBack (readSplit ownerRead)))
        (trans (cong (appendTransitions (cutFront outer)) (cutExact (readSplit ownerRead))) (cutExact outer)))) aligned
