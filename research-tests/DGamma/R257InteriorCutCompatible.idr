module DGamma.R257InteriorCutCompatible

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.R257InteriorLabel
import DGamma.R257InteriorLabelNotRoot
import DGamma.R257InteriorWord
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Interpret an interior suffix on *any* availability trail of the exact
||| trace. Checking the full suffix and its endpoint is stronger than an
||| insertion-at-a-cut snapshot. No new trajectory is constructed.
public export
0 r257InteriorCutCompatible :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (component : Component key value world error) ->
  ((state : SystemState name key value world error) ->
    rootDeclaredProvisionsFree name key world error value keyEq component state = True) ->
  {first, stop : SystemState name key value world error} -> {trace : Transitions first stop} ->
  (trail : AvailabilityTrace name key world error value trace) ->
  (at : Nat) -> LTE at (transitionCount trace) -> r257InteriorWord (drop at (o19ActionWord trace)) = True ->
  rootCutCompatible name key world error value nameEq keyEq component at trail = True
r257InteriorCutCompatible nameEq keyEq component free (AvailabilityEnd state) Z within known = free state
r257InteriorCutCompatible nameEq keyEq component free (AvailabilityEnd state) (S at) within known = case within of LTEZero impossible
r257InteriorCutCompatible nameEq keyEq component free (AvailabilityStep first edge rest tail) (S at) (LTESucc within) known =
  r257InteriorCutCompatible nameEq keyEq component free tail at within known
r257InteriorCutCompatible {name} {key} {world} {error} {value}
    nameEq keyEq component free (AvailabilityStep first (Fired ne ke action tag checked) rest tail) Z within known =
  case split (r257InteriorLabel action) (r257InteriorWord (o19ActionWord rest)) known of
    (headOK, tailOK) => rewrite free first in
      rewrite r257InteriorLabelNotRoot nameEq first action headOK in
      r257InteriorCutCompatible nameEq keyEq component free tail Z LTEZero tailOK
  where
    0 split : (left, right : Bool) -> left && right = True -> (left = True, right = True)
    split False _ proved = case proved of Refl impossible
    split True _ proved = (Refl, proved)
