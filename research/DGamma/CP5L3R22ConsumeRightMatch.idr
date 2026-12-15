module DGamma.CP5L3R22ConsumeRightMatch

import DGamma.CP3
import DGamma.CP5L3R22MatchDomains
import DGamma.CP5L3R22SpliceMembership
import Data.List
import Data.List.Elem

%default total
%unbound_implicits off

||| The current right birth consumes the specified left pending occurrence.
||| The stored match remains in its original left-to-right orientation.
public export
0 l3r22ConsumeRightMatch :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {mapping : RegistrationGenerationBijection name} ->
  {futureL, pendingR, futureR : List (RegistrationEvent name key world error value)} ->
  {right : RegistrationEvent name key world error value} ->
  (prior : List (RegistrationEvent name key world error value)) ->
  (left : RegistrationEvent name key world error value) ->
  (later : List (RegistrationEvent name key world error value)) ->
  RegistrationEventMatch mapping left right ->
  L3R22MatchDomains mapping (prior ++ later) futureL pendingR futureR ->
  L3R22MatchDomains mapping (prior ++ (left :: later)) futureL pendingR (right :: futureR)
l3r22ConsumeRightMatch {name} {key} {world} {error} {value} {mapping} {futureL} {pendingR} {futureR} {right}
  prior left later matched tail = case l3r22SpliceMembership prior left later of
    (used, classify, lift) => MkL3R22MatchDomains (forward classify) (backward used lift)
  where
    0 forward :
      ((event : RegistrationEvent name key world error value) -> Elem event (prior ++ (left :: later)) ->
        Either (event = left) (Elem event (prior ++ later))) ->
      (event : RegistrationEvent name key world error value) ->
      Either (Elem event (prior ++ (left :: later))) (Elem event futureL) ->
      (peer : RegistrationEvent name key world error value **
        (Either (Elem peer pendingR) (Elem peer (right :: futureR)), RegistrationEventMatch mapping event peer))
    forward classify event (Left pending) = case classify event pending of
      Left Refl => (right ** (Right Here, matched))
      Right remaining => case matchForward tail event (Left remaining) of
        (peer ** (Left found, exact)) => (peer ** (Left found, exact))
        (peer ** (Right found, exact)) => (peer ** (Right (There found), exact))
    forward classify event (Right future) = case matchForward tail event (Right future) of
      (peer ** (Left found, exact)) => (peer ** (Left found, exact))
      (peer ** (Right found, exact)) => (peer ** (Right (There found), exact))

    0 backward : Elem left (prior ++ (left :: later)) ->
      ((event : RegistrationEvent name key world error value) -> Elem event (prior ++ later) ->
        Elem event (prior ++ (left :: later))) ->
      (event : RegistrationEvent name key world error value) ->
      Either (Elem event pendingR) (Elem event (right :: futureR)) ->
      (peer : RegistrationEvent name key world error value **
        (Either (Elem peer (prior ++ (left :: later))) (Elem peer futureL), RegistrationEventMatch mapping peer event))
    backward used lift _ (Right Here) = (left ** (Left used, matched))
    backward used lift event (Left pending) = case matchBackward tail event (Left pending) of
      (peer ** (Left found, exact)) => (peer ** (Left (lift peer found), exact))
      (peer ** (Right found, exact)) => (peer ** (Right found, exact))
    backward used lift event (Right (There future)) = case matchBackward tail event (Right future) of
      (peer ** (Left found, exact)) => (peer ** (Left (lift peer found), exact))
      (peer ** (Right found, exact)) => (peer ** (Right found, exact))
