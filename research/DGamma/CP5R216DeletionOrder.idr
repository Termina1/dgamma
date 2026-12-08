module DGamma.CP5R216DeletionOrder

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5O19CartesianLengthSpike
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

0 sourceSuccessorOrdinal : (base : Maybe Nat) -> (at : Nat) -> map S base = Just at ->
  (prior : Nat ** (base = Just prior, at = S prior))
sourceSuccessorOrdinal Nothing at Refl impossible
sourceSuccessorOrdinal (Just before) _ Refl = (before ** (Refl, Refl))
