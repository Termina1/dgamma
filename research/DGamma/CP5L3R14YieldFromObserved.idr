module DGamma.CP5L3R14YieldFromObserved

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R14YieldEvidence
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 l3r14YieldFromObserved : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) ->
  (parent : name) -> (child : Component key value world error) ->
  (before : SystemState name key value world error) ->
  (observed : Maybe (Fiber name key value world error)) ->
  lookupFiber @{nameEq} parent (registry before) = observed ->
  L3R14YieldEvidence protocol child observed ->
  ParentRegistrationYield protocol nameEq parent child before
l3r14YieldFromObserved protocol nameEq parent child before
  (Just (MkFiber component role flag table (Reloading (step :: rest) acc view))) exact
  (member, (pr ** parentRanked), (cr ** childRanked), (tag ** (tagged, cataloged))) =
  MkParentRegistrationYield (MkFiber component role flag table (Reloading (step :: rest) acc view))
    exact step rest acc view Refl member pr cr parentRanked childRanked tag tagged cataloged
l3r14YieldFromObserved _ _ _ _ _ (Just (MkFiber _ _ _ _ (Reloading [] _ _))) _ unavailable = absurd unavailable
l3r14YieldFromObserved _ _ _ _ _ (Just (MkFiber _ _ _ _ (Inactive _))) _ unavailable = absurd unavailable
l3r14YieldFromObserved _ _ _ _ _ (Just (MkFiber _ _ _ _ (Active _ _))) _ unavailable = absurd unavailable
l3r14YieldFromObserved _ _ _ _ _ (Just (MkFiber _ _ _ _ (Unloading _ _ _))) _ unavailable = absurd unavailable
l3r14YieldFromObserved _ _ _ _ _ Nothing _ unavailable = absurd unavailable
