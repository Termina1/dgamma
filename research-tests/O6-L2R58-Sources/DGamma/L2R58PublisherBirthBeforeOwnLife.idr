module DGamma.L2R58PublisherBirthBeforeOwnLife

import Data.List
import Data.Nat
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R33AppendedLocations
import DGamma.L2R33LocatedPrefix
import DGamma.L2R58NoLocatedOwnerLife

%default total
%unbound_implicits off

||| Factor the physical comparison at the real append cut. Its caller
||| supplies actual earlier-birth and no-earlier-owner certificates for
||| that very cut (C03 and C05 on the publishers' tape).
export
0 publisherBirthBeforeOwnLifeAtCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, cut, end : SystemState name key value world error} ->
  {0 root : name} -> {0 comp : Component key value world error} ->
  (past : Transitions first cut) -> (tail : Transitions cut end) ->
  (0 clear : NoLifecycleBy root past) ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) (appendTransitions past tail)) ->
  (0 earlier : LT (locatedActionOrdinal birth) (transitionCount past)) ->
  {0 action : Action name key value world error} ->
  (site : LocatedActionOccurrence action (appendTransitions past tail)) ->
  (0 life : isLifecycleAction action = True) -> (0 own : actionOwner action = root) ->
  LT (locatedActionOrdinal birth) (locatedActionOrdinal site)
publisherBirthBeforeOwnLifeAtCut past tail clear birth earlier site life own =
  case classifyNativeAppend past tail site of
    Left inside => void (noLocatedOwnerLife clear (prefixLocatedAction site inside) life own)
    Right outside => transitive earlier outside
