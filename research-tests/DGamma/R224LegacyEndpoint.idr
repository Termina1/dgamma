module DGamma.R224LegacyEndpoint

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Core
import DGamma.Coeffects
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact view equality implies identity-renamed provider-word equality.
export
0 legacyIdentityView : {name, key : Type} -> {deps : List key} ->
  (left, right : View name deps) -> left = right -> ViewRelatedBy identityNameBijection left right
legacyIdentityView {name} left right exact = trans (idWord (viewProviders left)) (cong viewProviders exact)
  where
    0 idWord : (xs : List name) -> map id xs = xs
    idWord [] = Refl
    idWord (x :: xs) = cong (x ::) (idWord xs)
