module DGamma.CP5L3R30RightRemovePacket

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CheckedWordLive
import DGamma.CP5L3R11CrossedLiveWord
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R16InactiveControlView
import DGamma.CP5L3R16ReadCleanInactive
import DGamma.CP5L3R28RightReach
import DGamma.CP5L3R30RightRemoveOccurrence
import DGamma.CP5L3R30RightRemoveSource
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The actual right ORemove 3 has parent 1 and removes live generation 3@8.
||| The source lookup and the native scan both refer to the located edge.
public export
0 l3r30RightRemovePacket :
  (packet : LocatedGeneratedOrchestration Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (DPair.fst (DPair.snd l3r28RightReach)) **
    ( generatedRemoval packet = True, generatedActor packet = 3,
      generatedParent packet = 1, generatedCurrent packet = MkRegistrationGeneration 3 8,
      locatedActionOrdinal (generatedOccurrence packet) = 19))
l3r30RightRemovePacket = pack l3r30RightRemoveOccurrence l3r30RightRemoveSource
  where
    0 pack :
      (seen : (removed : LocatedActionOccurrence (ORemove 3) (DPair.fst (DPair.snd l3r28RightReach)) **
        ( locatedActionOrdinal removed = 19,
          L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search)
            (l3r7FixtureWord True) (beforeActionOccurrence removed)))) ->
      l3r16InactiveControlView (lookupFiber @{the (DecEq Nat) %search} 3
        (registry (actionBeforeState (DPair.fst seen)))) =
        Just (l3r7FixtureComponent 3, ChildOf 1, True, True) ->
      (packet : LocatedGeneratedOrchestration Nat Void Unit Void (const Unit)
        (the (DecEq Nat) %search) (DPair.fst (DPair.snd l3r28RightReach)) **
        ( generatedRemoval packet = True, generatedActor packet = 3,
          generatedParent packet = 1, generatedCurrent packet = MkRegistrationGeneration 3 8,
          locatedActionOrdinal (generatedOccurrence packet) = 19))
    pack (removed ** (position, prefixWord)) observed =
      case l3r16ReadCleanInactive (lookupFiber @{the (DecEq Nat) %search} 3
        (registry (actionBeforeState removed))) (l3r7FixtureComponent 3) (ChildOf 1) True observed of
        (table ** found) => case l3r11CheckedWordLive 0 [] prefixWord of
          (site ** scanned) => (MkLocatedGeneratedOrchestration 3 True removed
            (MkFiber (l3r7FixtureComponent 3) (ChildOf 1) True table (Inactive Nothing)) 1 found Refl
            site (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r7FixtureWord True)) scanned
            (MkRegistrationGeneration 3 8)
            (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 3) (l3r11CrossedLiveWord True)) **
              (Refl, Refl, Refl, Refl, position))
