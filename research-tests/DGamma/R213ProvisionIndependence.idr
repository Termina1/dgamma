module DGamma.R213ProvisionIndependence

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.Unified
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213LocalRowMaps
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Empty *declaration*, not empty key type: capability confinement implies
||| a normalization result always clears its row, even on arbitrary origins.
public export
0 noOwnedValues : {key : Type} -> {value : key -> Type} ->
  (table : OwnedTable key value (MkCoeffectSpec [] UniqueNil)) ->
  ownedValues table = emptyContext
noOwnedValues (MkOwnedTable (MkCoeffectContext [] UniqueNil) sound) = Refl
noOwnedValues (MkOwnedTable (MkCoeffectContext (Bind selected observed :: rows) unique) sound) =
  case sound selected Here of _ impossible
