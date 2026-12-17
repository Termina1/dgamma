module DGamma.R271ImageSplit

import Data.List
import DGamma.Calculus
import DGamma.CP3
import DGamma.R268ImageRibbon
import DGamma.R268NativeCut
import DGamma.R268ReadWord
import DGamma.R268RibbonWord
import DGamma.R270OwnerImageRead

%default total
%unbound_implicits off

||| Factor the exact target at the joined image segment, including the
||| outside suffix. This is the native split used for the grammar fold.
public export
0 r271ImageSplit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {at : Nat} -> (outer : R268NativeCut tape at) -> {ownerWord : List (Action name key value world error, RuleTag)} ->
  (ownerRead : R268ReadWord (cutBack outer) ownerWord) -> {points : List Nat} ->
  (ribbon : R268ImageRibbon tape points) -> (window : R270OwnerImageRead outer ownerRead ribbon) ->
  appendTransitions (appendTransitions (cutFront outer) (cutFront (readSplit ownerRead)))
    (appendTransitions (cutFront (readSplit (imageRead window))) (cutBack (readSplit (imageRead window)))) = tape
r271ImageSplit outer ownerRead ribbon window =
  trans (cong (appendTransitions (appendTransitions (cutFront outer) (cutFront (readSplit ownerRead))))
    (cutExact (readSplit (imageRead window))))
    (trans (appendTransitionsAssociative (cutFront outer) (cutFront (readSplit ownerRead)) (cutBack (readSplit ownerRead)))
      (trans (cong (appendTransitions (cutFront outer)) (cutExact (readSplit ownerRead))) (cutExact outer)))
