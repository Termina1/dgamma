module DGamma.R248R213RightBlockFromInspector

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
import DGamma.R248R213InspectRight
import DGamma.R248R213RightObserved
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the full checked owner block returned by the restricted
||| checker; this is not the previously constructed hand-checked block.
public export
0 r248R213RightBlockFromInspector :
  (block : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    0 (licensedTrace r213PairPlan) ** r248R213InspectRight = Just block)
r248R213RightBlockFromInspector = consume r248R213InspectRight Refl r248R213RightObserved
  where
    0 consume : (observed : Maybe (LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue
      (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 (licensedTrace r213PairPlan))) ->
      r248R213InspectRight = observed ->
      map (\block => (transitionCount (traceBeforeBlock block), transitionCount (blockBody block),
        transitionCount (traceAfterBlock block))) observed = Just (10, 7, 0) ->
      (block : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
        0 (licensedTrace r213PairPlan) ** r248R213InspectRight = Just block)
    consume Nothing _ equation = case equation of Refl impossible
    consume (Just block) exact _ = (block ** exact)
