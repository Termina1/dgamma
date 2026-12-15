module DGamma.R250PairedRootsBeforeLife

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250MovedSuffix
import DGamma.R250PairedTape
import DGamma.R250PairedBirthRead
import Control.Order
import Data.Fin
import Data.List
import Data.Nat
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The root inputs precede all lifecycle actions here, which suffices
||| for each actual native root's own-lifecycle placement field.
public export
0 r250PairedRootsBeforeLife : (side : Bool) -> {root : Nat} ->
  {component : Component R45Key R45Value Unit String} -> {action : Action Nat R45Key R45Value Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root component) (r250PairedTape side)) ->
  (lifecycle : LocatedActionOccurrence action (r250PairedTape side)) ->
  isLifecycleAction action = True -> LT (locatedActionOrdinal birth) (locatedActionOrdinal lifecycle)
r250PairedRootsBeforeLife side {root} {component} {action} birth lifecycle life =
  transitive (r250PairedBirthRead side (locatedActionOrdinal birth) root Root component
    (rawClosingActionAtLocated Nat R45Key Unit String R45Value (r250PairedTape side) (OInsert root Root component) birth))
    (later (locatedActionOrdinal lifecycle)
      (rawClosingActionAtLocated Nat R45Key Unit String R45Value (r250PairedTape side) action lifecycle))
  where
    0 later : (ordinal : Nat) ->
      rawClosingActionAt Nat R45Key Unit String R45Value ordinal (r250PairedTape side) = Just action -> LTE 3 ordinal
    later Z read = case trans (cong isLifecycleAction (justInjective read)) life of Refl impossible
    later (S Z) read = case trans (cong isLifecycleAction (justInjective read)) life of Refl impossible
    later (S (S Z)) read = case trans (cong isLifecycleAction (justInjective read)) life of Refl impossible
    later (S (S (S offset))) read = LTESucc (LTESucc (LTESucc LTEZero))
