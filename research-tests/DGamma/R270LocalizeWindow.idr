module DGamma.R270LocalizeWindow

import Data.List
import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.R236NativeTape
import DGamma.R268ContiguousRibbon
import DGamma.R268ImageRibbon
import DGamma.R268NativeCut
import DGamma.R268ReadWord
import DGamma.R268RibbonWord
import DGamma.R270LocalRibbon
import DGamma.R270LocalizeContiguous
import DGamma.R270OwnerImageRead
import DGamma.R270RibbonCoverage

%default total
%unbound_implicits off

||| Use the cuts of the actual native read as the localization domain.
||| Its physical start and width, not just its printed word, fix it.
public export
0 r270LocalizeWindow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {at : Nat} -> (outer : R268NativeCut tape at) -> {ownerWord : List (Action name key value world error, RuleTag)} ->
  (ownerRead : R268ReadWord (cutBack outer) ownerWord) -> {points : List Nat} ->
  (ribbon : R268ImageRibbon tape points) -> (window : R270OwnerImageRead outer ownerRead ribbon) ->
  R270LocalRibbon (appendTransitions (cutFront outer) (cutFront (readSplit ownerRead))) (cutFront (readSplit (imageRead window))) ribbon
r270LocalizeWindow outer ownerRead R268ImagesEnd window = ()
r270LocalizeWindow {at} outer ownerRead (R268ImageThen {at = firstAt} site tail) window =
  case exactCoverage window of
    (starts, contiguous) => place contiguous (trans starts (trans (cong (at +) (cutWidth (readSplit ownerRead)))
      (sym (trans (r236NativeAppendCount (cutFront outer) (cutFront (readSplit ownerRead)))
        (cong2 (+) (cutWidth outer) (cutWidth (readSplit ownerRead)))))))
  where
    0 place : R268ContiguousRibbon (R268ImageThen site tail) -> firstAt = transitionCount (appendTransitions (cutFront outer) (cutFront (readSplit ownerRead))) ->
      R270LocalRibbon (appendTransitions (cutFront outer) (cutFront (readSplit ownerRead))) (cutFront (readSplit (imageRead window))) (R268ImageThen site tail)
    place contiguous starts = r270LocalizeContiguous (appendTransitions (cutFront outer) (cutFront (readSplit ownerRead)))
      (cutFront (readSplit (imageRead window))) (cutBack (readSplit (imageRead window)))
      (trans (cong (appendTransitions (appendTransitions (cutFront outer) (cutFront (readSplit ownerRead))))
        (cutExact (readSplit (imageRead window))))
        (trans (appendTransitionsAssociative (cutFront outer) (cutFront (readSplit ownerRead)) (cutBack (readSplit ownerRead)))
          (trans (cong (appendTransitions (cutFront outer)) (cutExact (readSplit ownerRead))) (cutExact outer)))) contiguous
      (replace {p = LTE (transitionCount (appendTransitions (cutFront outer) (cutFront (readSplit ownerRead))))} (sym starts) reflexive)
      (replace {p = \bound => LTE bound (transitionCount (appendTransitions (cutFront outer) (cutFront (readSplit ownerRead))) +
        transitionCount (cutFront (readSplit (imageRead window))))}
        (sym (cong2 (+) starts (sym (cutWidth (readSplit (imageRead window)))))) reflexive)
