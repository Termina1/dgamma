module DGamma.R245R189ReachedBirthPair

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19StableRootsSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R228R189LegacyTwin
import DGamma.R245R189StableRootWord
import DGamma.R245TwoStableRootOccurrences
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce, rather than take as arguments, the two ordered physical root
||| births on the migrated R189 output and authenticate their original raw
||| generations. This does not equate original and target birth ordinals.
public export
0 r245R189ReachedBirthPair :
  (zero : LocatedActionOccurrence (OInsert 0 Root r45Child) (blockSwapTrace restoredR189Supported) **
   one : LocatedActionOccurrence (OInsert 1 Root r45Child) (blockSwapTrace restoredR189Supported) **
   (LT (locatedActionOrdinal zero) (locatedActionOrdinal one),
    locatedRegistrationGeneration (replayActionOrigin (blockSwapOccurrenceCorrespondence restoredR189Supported) zero) =
      MkRegistrationGeneration 0 0,
    locatedRegistrationGeneration (replayActionOrigin (blockSwapOccurrenceCorrespondence restoredR189Supported) one) =
      MkRegistrationGeneration 1 1))
r245R189ReachedBirthPair =
  case r245TwoStableRootOccurrences
    (replace {p = StableRootTape r45NameEq (blockSwapTrace restoredR189Supported)} r245R189StableRootWord
      (DPair.snd (nativeStableRootTape r45NameEq (restoredIndependentState 0) (blockSwapTrace restoredR189Supported)))) of
    (zero ** one ** (_, _, ordered)) => (zero ** one ** (ordered, origin 0 zero, origin 1 one))
  where
    0 origin : (root : Nat) -> (birth : LocatedActionOccurrence (OInsert root Root r45Child) (blockSwapTrace restoredR189Supported)) ->
      locatedRegistrationGeneration (replayActionOrigin (blockSwapOccurrenceCorrespondence restoredR189Supported) birth) =
        MkRegistrationGeneration root root
    origin root birth = cong (MkRegistrationGeneration root)
      (restoredBirthPosition root
        (locatedActionOrdinal (replayActionOrigin (blockSwapOccurrenceCorrespondence restoredR189Supported) birth))
        (rawInsertionNameAtLocated Nat R45Key Unit String R45Value (restoredIndependentTrace False) root Root r45Child
          (replayActionOrigin (blockSwapOccurrenceCorrespondence restoredR189Supported) birth)))
