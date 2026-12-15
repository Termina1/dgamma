module DGamma.L2R91OriginalCutValid

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R72OriginalPacketCut
import DGamma.L2R72PhysicalCut
import DGamma.L2R91CheckedTargetInFixture

%default total
%unbound_implicits off

||| Validity at the exact proposed cut: the empty aligned prefix has the
||| original initial validity, and a nonempty one has its real last Fired
||| target. No argument inverts the first packet edge's target test at its source.
export
0 originalCutValid :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (old : OriginalPacketCut root comp birth cut) ->
  registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (cutState cut) = True
originalCutValid birth cut old = atEnd (cutPrefix cut) (originalInitialValid old)
  where
    0 fromLast : {before, current, end : SystemState Nat Bool (\_ => Unit) Unit String} ->
      (edge : Transition before current) -> (later : Transitions current end) ->
      registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} end = True
    fromLast edge NoTransitions = checkedTargetInFixture edge
    fromLast edge (MoreTransitions next later) = fromLast next later

    0 atEnd : {start, end : SystemState Nat Bool (\_ => Unit) Unit String} -> (history : Transitions start end) ->
      (0 initial : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} start = True) ->
      registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} end = True
    atEnd NoTransitions initial = initial
    atEnd (MoreTransitions edge rest) initial = fromLast edge rest
