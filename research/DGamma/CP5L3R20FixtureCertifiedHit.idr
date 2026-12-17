module DGamma.CP5L3R20FixtureCertifiedHit

import DGamma.CP3
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14VoidKeyProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R18AnchorFailure
import DGamma.CP5L3R18BirthCandidate
import DGamma.CP5L3R18PoolMatch
import DGamma.CP5L3R20ActivationPair
import DGamma.CP5L3R20BirthEligibility
import DGamma.CP5L3R20FixtureActivationPairs
import DGamma.CP5L3R20FixtureCandidate
import DGamma.CP5L3R20FixtureEligibility
import DGamma.CP5L3R20FixturePool
import DGamma.CP5L3R20FixtureSelect
import DGamma.CP5L3R20FixtureSelectExact
import DGamma.CP5L3R20SelectFromPairs
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.Calculus
import DGamma.Coeffects
import Data.Fin
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Consume the actual observed selector result. The success equation
||| and the independent ancestry certificate are both at the returned
||| candidate, without a theorem equating arbitrary candidates by key.
public export
0 l3r20FixtureCertifiedHit : (sideL, sideR : Bool) -> (role : Fin 3) ->
  (picked : L3R18BirthCandidate l3r14CrossedProtocol (l3r15FixtureCursor sideR) **
    ( l3r20FixtureSelect sideL sideR role (l3r20FixturePool sideR) = Right (L3R18OnlyInPool picked),
      L3R20BirthEligibility (l3r20FixtureActivationPairs sideL sideR) (l3r20FixtureCandidate sideL role) picked ))
l3r20FixtureCertifiedHit sideL sideR role = observe
  (l3r20FixtureSelect sideL sideR role (l3r20FixturePool sideR))
  (l3r20FixtureSelectExact sideL sideR role)
  where
    0 observe :
      (seen : Either L3R18AnchorFailure (L3R18PoolMatch (L3R18BirthCandidate l3r14CrossedProtocol (l3r15FixtureCursor sideR)))) ->
      seen = Right (L3R18OnlyInPool (l3r20FixtureCandidate sideR role)) ->
      (picked : L3R18BirthCandidate l3r14CrossedProtocol (l3r15FixtureCursor sideR) **
        ( seen = Right (L3R18OnlyInPool picked),
          L3R20BirthEligibility (l3r20FixtureActivationPairs sideL sideR) (l3r20FixtureCandidate sideL role) picked ))
    observe (Right (L3R18OnlyInPool _)) Refl =
      (l3r20FixtureCandidate sideR role ** (Refl, l3r20FixtureEligibility sideL sideR role))
