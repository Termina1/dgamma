module DGamma.CP5L3R22ConsumeLeftMatch

import DGamma.CP3
import DGamma.CP5L3R22MatchDomains
import DGamma.CP5L3R22SpliceMembership
import Data.List
import Data.List.Elem

%default total
%unbound_implicits off

||| The current left birth consumes the specified right pending occurrence.
||| Every other query is passed to the actual tail match, with its member
||| transported through the splice but its matching witness left unchanged.
public export
0 l3r22ConsumeLeftMatch :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {mapping : RegistrationGenerationBijection name} ->
  {pendingL, futureL, futureR : List (RegistrationEvent name key world error value)} ->
  {left : RegistrationEvent name key world error value} ->
  (prior : List (RegistrationEvent name key world error value)) ->
  (right : RegistrationEvent name key world error value) ->
  (later : List (RegistrationEvent name key world error value)) ->
  RegistrationEventMatch mapping left right ->
  L3R22MatchDomains mapping pendingL futureL (prior ++ later) futureR ->
  L3R22MatchDomains mapping pendingL (left :: futureL) (prior ++ (right :: later)) futureR
l3r22ConsumeLeftMatch {name} {key} {world} {error} {value} {mapping} {pendingL} {futureL} {futureR} {left}
  prior right later matched tail = case l3r22SpliceMembership prior right later of
    (used, classify, lift) => MkL3R22MatchDomains (forward used lift) (backward classify)
  where
    0 forward : Elem right (prior ++ (right :: later)) ->
      ((event : RegistrationEvent name key world error value) -> Elem event (prior ++ later) ->
        Elem event (prior ++ (right :: later))) ->
      (event : RegistrationEvent name key world error value) ->
      Either (Elem event pendingL) (Elem event (left :: futureL)) ->
      (peer : RegistrationEvent name key world error value **
        (Either (Elem peer (prior ++ (right :: later))) (Elem peer futureR), RegistrationEventMatch mapping event peer))
    forward used lift _ (Right Here) = (right ** (Left used, matched))
    forward used lift event (Left pending) = case matchForward tail event (Left pending) of
      (peer ** (Left found, exact)) => (peer ** (Left (lift peer found), exact))
      (peer ** (Right found, exact)) => (peer ** (Right found, exact))
    forward used lift event (Right (There future)) = case matchForward tail event (Right future) of
      (peer ** (Left found, exact)) => (peer ** (Left (lift peer found), exact))
      (peer ** (Right found, exact)) => (peer ** (Right found, exact))

    0 backward :
      ((event : RegistrationEvent name key world error value) -> Elem event (prior ++ (right :: later)) ->
        Either (event = right) (Elem event (prior ++ later))) ->
      (event : RegistrationEvent name key world error value) ->
      Either (Elem event (prior ++ (right :: later))) (Elem event futureR) ->
      (peer : RegistrationEvent name key world error value **
        (Either (Elem peer pendingL) (Elem peer (left :: futureL)), RegistrationEventMatch mapping peer event))
    backward classify event (Left pending) = case classify event pending of
      Left Refl => (left ** (Right Here, matched))
      Right remaining => case matchBackward tail event (Left remaining) of
        (peer ** (Left found, exact)) => (peer ** (Left found, exact))
        (peer ** (Right found, exact)) => (peer ** (Right (There found), exact))
    backward classify event (Right future) = case matchBackward tail event (Right future) of
      (peer ** (Left found, exact)) => (peer ** (Left found, exact))
      (peer ** (Right found, exact)) => (peer ** (Right (There found), exact))
