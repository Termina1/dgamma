module DGamma.CP5L3R22R21ResolveDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R18ResidentBirth
import DGamma.CP5L3R21CoverResidentDemand
import DGamma.CP5L3R21DemandStamps
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R22R21DemandMember
import DGamma.CP5L3R22R21DemandStamp
import DGamma.CP5L3R22R21EventDescriptor
import DGamma.CP5L3R22R21ExactMatch
import DGamma.CP5L3R22SurvivingMatch
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Resolve *any* independently covered resident demand of this pair. The
||| opposite event returned by the real scanner has a demanded resident
||| birth also. Both children keep their own native opening occurrences.
public export
0 l3r22R21ResolveDemand : (side : Bool) -> (stamp : RegistrationGeneration Nat) ->
  Elem stamp (l3r21DemandStamps {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    (the (DecEq Nat) %search) (l3r11WordLiveEnvironment (the (DecEq Nat) %search) Z [] (l3r21RetainedWord side))
    (registry (DPair.fst (l3r21RetainedReach side)))) ->
  ( peer : RegistrationGeneration Nat **
    ( peer = eventChildGeneration (l3r22R21EventDescriptor (not side)),
      (if side then generationBackward (snd l3r21FixedMaps) stamp else generationForward (snd l3r21FixedMaps) stamp) = peer,
      L3R18ResidentBirth l3r14CrossedProtocol (l3r21RetainedCursor side)
        (l3r11WordLiveEnvironment (the (DecEq Nat) %search) Z [] (l3r21RetainedWord side))
        (generationName stamp) (generationBirthOrdinal stamp) 0 0 0 2 (l3r7FixtureComponent 3),
      L3R18ResidentBirth l3r14CrossedProtocol (l3r21RetainedCursor (not side))
        (l3r11WordLiveEnvironment (the (DecEq Nat) %search) Z [] (l3r21RetainedWord (not side)))
        (generationName peer) (generationBirthOrdinal peer) 0 0 0 2 (l3r7FixtureComponent 3),
      LocatedActionOccurrence (LBegin (generationName stamp)) (cutTape (l3r21RetainedCursor side)),
      LocatedActionOccurrence (LBegin (generationName peer)) (cutTape (l3r21RetainedCursor (not side))) ) )
l3r22R21ResolveDemand False stamp demanded = case l3r21CoverResidentDemand False stamp demanded of
  (resident, (opening ** _)) => case l3r21CoverResidentDemand True
    (eventChildGeneration (l3r22R21EventDescriptor True)) (l3r22R21DemandMember True) of
      (residentPeer, (peerOpening ** _)) => (_ **
        (Refl, trans (cong (generationForward (snd l3r21FixedMaps)) (l3r22R21DemandStamp False stamp demanded))
          (matchedChildGeneration (retainedMatch (l3r22R21ExactMatch False))), resident, residentPeer, opening, peerOpening))
l3r22R21ResolveDemand True stamp demanded = case l3r21CoverResidentDemand True stamp demanded of
  (resident, (opening ** _)) => case l3r21CoverResidentDemand False
    (eventChildGeneration (l3r22R21EventDescriptor False)) (l3r22R21DemandMember False) of
      (residentPeer, (peerOpening ** _)) => (_ **
        (Refl, trans (cong (generationBackward (snd l3r21FixedMaps)) (l3r22R21DemandStamp True stamp demanded))
          (trans (cong (generationBackward (snd l3r21FixedMaps))
            (sym (matchedChildGeneration (retainedMatch (l3r22R21ExactMatch True))))) (generationLeftInverse (snd l3r21FixedMaps) _)),
          resident, residentPeer, opening, peerOpening))
