module DGamma.R270ReadCoveredImages

import Data.List
import DGamma.Calculus
import DGamma.CP3
import DGamma.R262NativeWord
import DGamma.R268BeforeMeasured
import DGamma.R268ImageRibbon
import DGamma.R268JoinCuts
import DGamma.R268JoinTail
import DGamma.R268NativeCut
import DGamma.R268ReadImageWindow
import DGamma.R268ReadOnEqualSuffix
import DGamma.R268ReadWord
import DGamma.R268RibbonWord
import DGamma.R269RibbonCoincides
import DGamma.R270RibbonCoverage

%default total
%unbound_implicits off

||| Read the already certified R268 word. The dependent equality takes
||| that native read to the literal suffix after the actual owner read.
public export
0 r270ReadCoveredImages : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {at : Nat} -> (outer : R268NativeCut tape at) -> {ownerWord : List (Action name key value world error, RuleTag)} ->
  (ownerRead : R268ReadWord (cutBack outer) ownerWord) -> {points : List Nat} ->
  (ribbon : R268ImageRibbon tape points) ->
  R270RibbonCoverage (at + transitionCount (cutFront (readSplit ownerRead))) ribbon ->
  R269RibbonCoincides (r268JoinCuts outer (readSplit ownerRead)) ribbon ->
  R268ReadWord (cutBack (readSplit ownerRead)) (r268RibbonWord ribbon)
r270ReadCoveredImages outer ownerRead R268ImagesEnd () () =
  MkR268ReadWord (MkR268NativeCut (cutState (readSplit ownerRead)) NoTransitions
    (cutBack (readSplit ownerRead)) Refl Refl) R262NativeEnd
r270ReadCoveredImages {tape} outer ownerRead (R268ImageThen first tail) (_, contiguous) (_, same) =
  r268ReadOnEqualSuffix (trans (sym (r268JoinTail outer (readSplit ownerRead))) same)
    (r268ReadImageWindow tape first tail contiguous)
