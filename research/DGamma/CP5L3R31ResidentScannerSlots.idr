module DGamma.CP5L3R31ResidentScannerSlots

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R17PendingSlot
import DGamma.CP5L3R18MatchedResidentBirth
import DGamma.CP5L3R18ResidentBirth
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R22R21EventDescriptor
import DGamma.CP5L3R22R21ExactMatch
import DGamma.CP5L3R22R21MatchedSlots
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R22RetainedStateAtStamp
import DGamma.CP5L3R22StateAt
import DGamma.CP5L3R22SurvivingMatch
import DGamma.CP5L3R31BackwardResident
import DGamma.CP5L3R31ForwardResident
import DGamma.CP5L3R31MatchedResidentSources
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Read native slot zero and protocol tag two at the exact R18 sources,
||| using either query to the R22 scanner. An equal source transports the
||| yield witness; no equality between two proof objects is required.
public export
0 l3r31ResidentScannerSlots : (fromRight : Bool) ->
  ( (yielded : ParentRegistrationYield l3r14CrossedProtocol (the (DecEq Nat) %search) 0
      (l3r7FixtureComponent 3) (cutState (birthCursor (nativeBirth (leftResident l3r31ForwardResident)))) **
      (L3R17PendingSlot yielded 0, yieldTag yielded = 2)),
    (yielded : ParentRegistrationYield l3r14CrossedProtocol (the (DecEq Nat) %search) 0
      (l3r7FixtureComponent 3) (cutState (birthCursor (nativeBirth (rightResident l3r31ForwardResident)))) **
      (L3R17PendingSlot yielded 0, yieldTag yielded = 2)),
    (yielded : ParentRegistrationYield l3r14CrossedProtocol (the (DecEq Nat) %search) 0
      (l3r7FixtureComponent 3) (cutState (birthCursor (nativeBirth (leftResident l3r31BackwardResident)))) **
      (L3R17PendingSlot yielded 0, yieldTag yielded = 2)),
    (yielded : ParentRegistrationYield l3r14CrossedProtocol (the (DecEq Nat) %search) 0
      (l3r7FixtureComponent 3) (cutState (birthCursor (nativeBirth (rightResident l3r31BackwardResident)))) **
      (L3R17PendingSlot yielded 0, yieldTag yielded = 2)) )
l3r31ResidentScannerSlots fromRight =
  ( move (fst (l3r31MatchedResidentSources fromRight)) (fst (l3r22R21MatchedSlots fromRight)),
    move (fst (snd (l3r31MatchedResidentSources fromRight))) (snd (l3r22R21MatchedSlots fromRight)),
    move (fst (snd (snd (l3r31MatchedResidentSources fromRight)))) (snd (l3r22R21MatchedSlots fromRight)),
    move (snd (snd (snd (l3r31MatchedResidentSources fromRight)))) (fst (l3r22R21MatchedSlots fromRight)) )
  where
    YieldAt : SystemState Nat Void (const Unit) Unit Void -> Type
    YieldAt state =
      (yielded : ParentRegistrationYield l3r14CrossedProtocol (the (DecEq Nat) %search) 0 (l3r7FixtureComponent 3) state **
        (L3R17PendingSlot yielded 0, yieldTag yielded = 2))

    0 move : {source, destination : SystemState Nat Void (const Unit) Unit Void} ->
      (0 exact : source = destination) -> YieldAt source -> YieldAt destination
    move exact observed = replace {p = YieldAt} exact observed
