module DGamma.L2R32ScheduledEarliest

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R18ReleaseInterval
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R32RouteBirths
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Coverage on the produced, whole native cursor. No claims are made here
||| for roots earlier than the cut, whose declarations/history may differ.
public export
record EarliestOnNativeTail
  (name, key, world, error : Type) (value : key -> Type) (ne : DecEq name) (ke : DecEq key)
  {initial, final : SystemState name key value world error} (run : Transitions initial final) (cut : Nat) where
  constructor MkEarliestOnNativeTail
  0 earliestNativeTailRoot : {root : name} -> {comp : Component key value world error} ->
    (birth : LocatedActionOccurrence (OInsert root Root comp) run) ->
    (0 inside : LTE cut (locatedActionOrdinal birth)) ->
    (DGamma.CP3.EarliestAvailableRootBirth name key world error value ne ke run root comp birth,
     lookupFiber {name} {key} {world} {error} {value} @{ne} root (registry (actionBeforeState birth)) = Nothing)
