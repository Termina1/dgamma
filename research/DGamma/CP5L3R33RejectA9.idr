module DGamma.CP5L3R33RejectA9

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R10LocatedHasEdge
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R30CheckedEdgeMember
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetirePacket
import DGamma.CP5L3R33RetiredFork
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Any A9 backward match for the actual right retirement must be a left
||| retirement. The literal checked left word has none, under any stamp map.
public export
0 l3r33RejectA9 : (historical : RegistrationGenerationBijection Nat) ->
  Not (GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
    (DPair.fst (DPair.snd (l3r21RetainedReach True))) (rightTape l3r33ActualFork) historical)
l3r33RejectA9 _ matched = case l3r33RetirePacket of
  (packet ** (retireKind, _, _, _, _)) => rejectLeft
    (generatedRemoval (generatedBackward matched packet)) (generatedActor (generatedBackward matched packet))
    (generatedOccurrence (generatedBackward matched packet)) (trans (generatedBackwardKind matched packet) retireKind)
  where
    kind : Action Nat Void (const Unit) Unit Void -> Bool
    kind (ORetire _) = True
    kind _ = False

    0 noKind : {events : List (Action Nat Void (const Unit) Unit Void)} ->
      {action : Action Nat Void (const Unit) Unit Void} -> All (\act => kind act = False) events ->
      Elem action events -> kind action = False
    noKind (attr :: _) Here = attr
    noKind (_ :: rest) (There later) = noKind rest later

    0 none : All (\action => kind action = False) (l3r21RetainedWord True)
    none = [Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl]

    0 rejectLeft : (removal : Bool) -> (actor : Nat) ->
      LocatedActionOccurrence (generatedOrchestrationAction Nat Void Unit Void (const Unit) removal actor)
        (DPair.fst (DPair.snd (l3r21RetainedReach True))) -> removal = False -> Void
    rejectLeft True _ _ Refl impossible
    rejectLeft False actor occurrence _ = case noKind none
      (replace {p = \action => Elem action (l3r21RetainedWord True)} (locatedAction occurrence)
        (l3r30CheckedEdgeMember (DPair.snd (DPair.snd (l3r21RetainedReach True))) (l3r10LocatedHasEdge occurrence))) of
          Refl impossible
