module DGamma.CP5L3R37RejectAsymmetricControls

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37BilateralControls
import DGamma.CP5L3R37ControlAction
import DGamma.CP5L3R37FromA9Packet
import DGamma.CP5L3R37StampedControl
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

||| The reduced backward requirement of the actual right removal would be a left
||| removal. The contradiction uses only action kind, not the stamp map.
public export
0 l3r37RejectAsymmetricControls : (historical : RegistrationGenerationBijection Nat) ->
  Not (L3R37BilateralControls (the (DecEq Nat) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd l3r28RightReach)) historical)
l3r37RejectAsymmetricControls _ matched = case l3r30RightRemovePacket of
  (native ** (removal, _, _, _, _)) => case l3r37FromA9Packet native of
    (source ** (sourceKind, _)) => case controlToLeft matched source of
      (target ** (sameKind, _)) => rejectLeft (controlRemoval target) (controlActor target)
        (controlOccurrence target) (trans sameKind (trans sourceKind removal))
  where
    0 rejectLeft : (kind : Bool) -> (actor : Nat) ->
      LocatedActionOccurrence (l3r37ControlAction Nat Void Unit Void (const Unit) kind actor)
        (DPair.fst (DPair.snd (l3r7FixtureReach False))) -> kind = True -> Void
    rejectLeft False _ _ same = case same of Refl impossible
    rejectLeft True actor occurrence _ = l3r30LeftWordNoRemove actor
      (replace {p = \action => Elem action (l3r7FixtureWord False)} (locatedAction occurrence)
        (l3r30CheckedEdgeMember (DPair.snd (DPair.snd (l3r7FixtureReach False)))
          (l3r10LocatedHasEdge occurrence)))
