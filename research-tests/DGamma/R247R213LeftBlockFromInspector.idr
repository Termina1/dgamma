module DGamma.R247R213LeftBlockFromInspector

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213ProvisionSource
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R247R213InspectLeft
import DGamma.R247R213LeftObserved
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the full checked owner block returned by the restricted
||| checker; this is not the previously constructed hand-checked block.
public export
0 r247R213LeftBlockFromInspector :
  (block : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    4 (licensedTrace r213PairPlan) ** r247R213InspectLeft = Just block)
r247R213LeftBlockFromInspector = consume r247R213InspectLeft Refl r247R213LeftObserved
  where
    0 consume : (observed : Maybe (LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue
      (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 4 (licensedTrace r213PairPlan))) ->
      r247R213InspectLeft = observed ->
      map (\block => (transitionCount (traceBeforeBlock block), transitionCount (blockBody block),
        transitionCount (traceAfterBlock block))) observed = Just (2, 7, 8) ->
      (block : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
        4 (licensedTrace r213PairPlan) ** r247R213InspectLeft = Just block)
    consume Nothing _ equation = case equation of Refl impossible
    consume (Just block) exact _ = (block ** exact)
