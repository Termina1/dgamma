module DGamma.CP5L3R22MatchDomains

import DGamma.CP3
import Data.List.Elem

%default total
%unbound_implicits off

||| A scanner suffix has two domains per side: already pending events and
||| native retained events yet to be visited. Coverage returns the actual
||| match consumed by the scanner plus membership in the peer's domain.
public export
record L3R22MatchDomains
  {name, key, world, error : Type} {value : key -> Type}
  (mapping : RegistrationGenerationBijection name)
  (pendingL, futureL, pendingR, futureR : List (RegistrationEvent name key world error value)) where
  constructor MkL3R22MatchDomains
  0 matchForward : (event : RegistrationEvent name key world error value) ->
    Either (Elem event pendingL) (Elem event futureL) ->
    (peer : RegistrationEvent name key world error value **
      (Either (Elem peer pendingR) (Elem peer futureR), RegistrationEventMatch mapping event peer))
  0 matchBackward : (event : RegistrationEvent name key world error value) ->
    Either (Elem event pendingR) (Elem event futureR) ->
    (peer : RegistrationEvent name key world error value **
      (Either (Elem peer pendingL) (Elem peer futureL), RegistrationEventMatch mapping peer event))
