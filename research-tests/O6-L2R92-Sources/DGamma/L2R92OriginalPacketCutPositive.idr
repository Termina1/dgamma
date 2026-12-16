module DGamma.L2R92OriginalPacketCutPositive

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R72OriginalPacketCut
import DGamma.L2R72PhysicalCut
import DGamma.L2R92ExactCrossingScreen
import DGamma.L2R92PositiveScreenAtPhysicalCut

%default total
%unbound_implicits off

||| The furnished original packet licenses the screen at this cut, before
||| any moved evaluator trial. This neither chooses a cut nor supplies
||| original insertion uniqueness, selected forcing, or phase acceptance.
export
0 originalPacketCutPositive :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (old : OriginalPacketCut root comp birth cut) ->
  (prior : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (beforeActionOccurrence birth)) ->
  DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) comp ordinal prior = True
originalPacketCutPositive {comp} birth cut old prior =
  positiveScreenAtPhysicalCut (fst fixtureDictionaries) (snd fixtureDictionaries) comp cut prior
    (exactCrossingScreen birth cut old)
