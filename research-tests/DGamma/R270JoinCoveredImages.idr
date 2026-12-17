module DGamma.R270JoinCoveredImages

import Data.List
import DGamma.Calculus
import DGamma.CP3
import DGamma.R268AppendReadWord
import DGamma.R268ImageRibbon
import DGamma.R268JoinCuts
import DGamma.R268NativeCut
import DGamma.R268ReadWord
import DGamma.R268RibbonWord
import DGamma.R269MatchReadOwner
import DGamma.R269RibbonCoincides
import DGamma.R269RibbonStartsAt
import DGamma.R270CoverageStartsAt
import DGamma.R270OwnerImageRead
import DGamma.R270ReadCoveredImages
import DGamma.R270RibbonCoverage

%default total
%unbound_implicits off

||| Use the existing dependent owner join and native word append, rather
||| than betting on the successful branches of the R268 inspectors.
public export
0 r270JoinCoveredImages : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {at : Nat} -> (outer : R268NativeCut tape at) -> {ownerWord : List (Action name key value world error, RuleTag)} ->
  (ownerRead : R268ReadWord (cutBack outer) ownerWord) -> {points : List Nat} ->
  (ribbon : R268ImageRibbon tape points) ->
  R270RibbonCoverage (at + transitionCount (cutFront (readSplit ownerRead))) ribbon ->
  R270OwnerImageRead outer ownerRead ribbon
r270JoinCoveredImages outer ownerRead ribbon covered =
  atExact (r269MatchReadOwner outer (readSplit ownerRead) ribbon (r270CoverageStartsAt ribbon covered))
  where
    0 atExact : R269RibbonCoincides (r268JoinCuts outer (readSplit ownerRead)) ribbon ->
      R270OwnerImageRead outer ownerRead ribbon
    atExact same = finish same (r270ReadCoveredImages outer ownerRead ribbon covered same)
      where
        0 finish : R269RibbonCoincides (r268JoinCuts outer (readSplit ownerRead)) ribbon ->
          R268ReadWord (cutBack (readSplit ownerRead)) (r268RibbonWord ribbon) ->
          R270OwnerImageRead outer ownerRead ribbon
        finish coincides images = MkR270OwnerImageRead covered coincides images (r268AppendReadWord ownerRead images) Refl
