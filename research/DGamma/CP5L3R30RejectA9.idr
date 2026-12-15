module DGamma.CP5L3R30RejectA9

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R10LocatedHasEdge
import DGamma.CP5L3R28RightReach
import DGamma.CP5L3R30CheckedEdgeMember
import DGamma.CP5L3R30LeftWordNoRemove
import DGamma.CP5L3R30RightRemovePacket
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Any A9 backward match of the actual right removal would be a left
||| removal. The contradiction uses only action kind, not the stamp map.
public export
0 l3r30RejectA9 : (historical : RegistrationGenerationBijection Nat) ->
  Not (GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd l3r28RightReach)) historical)
l3r30RejectA9 _ matched = case l3r30RightRemovePacket of
  (rightPacket ** (removal, _, _, _, _)) => rejectLeft
    (generatedRemoval (generatedBackward matched rightPacket))
    (generatedActor (generatedBackward matched rightPacket))
    (generatedOccurrence (generatedBackward matched rightPacket))
    (trans (generatedBackwardKind matched rightPacket) removal)
  where
    0 rejectLeft : (kind : Bool) -> (actor : Nat) ->
      LocatedActionOccurrence (generatedOrchestrationAction Nat Void Unit Void (const Unit) kind actor)
        (DPair.fst (DPair.snd (l3r7FixtureReach False))) -> kind = True -> Void
    rejectLeft False _ _ same = case same of Refl impossible
    rejectLeft True actor occurrence _ = l3r30LeftWordNoRemove actor
      (replace {p = \action => Elem action (l3r7FixtureWord False)} (locatedAction occurrence)
        (l3r30CheckedEdgeMember (DPair.snd (DPair.snd (l3r7FixtureReach False)))
          (l3r10LocatedHasEdge occurrence)))
