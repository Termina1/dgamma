module DGamma.L2R68PlaceCheckedRootAtSplit

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R32NativeBarriers
import DGamma.L2R32ProductionCut
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Produce placement for the checked birth in an authenticated physical
||| split. Extending its future does not change the cut or available keys.
export
0 placeCheckedRootAtSplit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b, c, d : SystemState name key value world error} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) -> (comp : Component key value world error) ->
  (past : Transitions a b) -> (future : Transitions c d) -> (whole : Transitions a d) ->
  (0 born : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (OInsert root Root comp) b = Just (OInsertTag, c)) ->
  (0 split : appendTransitions past (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag born) future) = whole) ->
  (0 barrier : ProductionBirthBarrier ne ke comp past) -> (at : Nat) -> (0 count : transitionCount past = at) ->
  (occ : LocatedActionOccurrence (OInsert root Root comp) whole **
    (locatedActionOrdinal occ = at,
     EarliestAvailableRootBirth name key world error value ne ke whole root comp occ,
     lookupFiber {name} {key} {world} {error} {value} @{ne} root (registry (actionBeforeState occ)) = Nothing))
placeCheckedRootAtSplit {b} {c} ne ke root comp past future whole born split barrier at count =
  case nativeProductionRootGuard ne ke root comp b c OInsertTag born of
    (free, absent) => (occurrence ** (count, earliestByImmediateBarrier ne ke occurrence free barrier, absent))
  where
    0 occurrence : LocatedActionOccurrence (OInsert root Root comp) whole
    occurrence = MkLocatedActionOccurrence b c past (Fired ne ke (OInsert root Root comp) OInsertTag born) future Refl split
