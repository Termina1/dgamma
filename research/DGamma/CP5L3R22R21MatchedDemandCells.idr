module DGamma.CP5L3R22R21MatchedDemandCells

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R18ResidentBirth
import DGamma.CP5L3R21DemandStamps
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R22ActiveCell
import DGamma.CP5L3R22R21CellAtDemand
import DGamma.CP5L3R22R21DemandMember
import DGamma.CP5L3R22R21EventDescriptor
import DGamma.CP5L3R22R21ResolveDemand
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow any resident demand through the *actual* matched peer to both
||| literal original endpoint cells. The historical match agrees with the
||| current raw image at this demand, not at arbitrary historical births.
||| No global control relation or canonical schedule is asserted.
public export
0 l3r22R21MatchedDemandCells : (side : Bool) -> (stamp : RegistrationGeneration Nat) ->
  Elem stamp (l3r21DemandStamps {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    (the (DecEq Nat) %search) (l3r11WordLiveEnvironment (the (DecEq Nat) %search) Z [] (l3r21RetainedWord side))
    (registry (DPair.fst (l3r21RetainedReach side)))) ->
  ( peer : RegistrationGeneration Nat **
    ( (if side then generationBackward (snd l3r21FixedMaps) stamp else generationForward (snd l3r21FixedMaps) stamp) = peer,
      (if side then renameBackward (fst l3r21FixedMaps) (generationName stamp) else renameForward (fst l3r21FixedMaps) (generationName stamp)) = generationName peer,
      L3R22ActiveCell (the (DecEq Nat) %search) (generationName stamp) (l3r7FixtureComponent 3) (ChildOf 0)
        (DPair.fst (l3r21RetainedReach side)),
      L3R22ActiveCell (the (DecEq Nat) %search) (generationName peer) (l3r7FixtureComponent 3) (ChildOf 0)
        (DPair.fst (l3r21RetainedReach (not side))) ) )
l3r22R21MatchedDemandCells False stamp demanded = case l3r22R21ResolveDemand False stamp demanded of
  (peer ** (exact, mapped, _, _, _, _)) => (peer **
    (mapped, trans (rawForward stamp) (cong generationName mapped), l3r22R21CellAtDemand False stamp demanded,
     l3r22R21CellAtDemand True peer (replace {p = \current => Elem current
       (l3r21DemandStamps {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
         (the (DecEq Nat) %search) (l3r11WordLiveEnvironment (the (DecEq Nat) %search) Z [] (l3r21RetainedWord True))
         (registry (DPair.fst (l3r21RetainedReach True))))} (sym exact) (l3r22R21DemandMember True))))
  where
    0 rawForward : (selected : RegistrationGeneration Nat) ->
      renameForward (fst l3r21FixedMaps) (generationName selected) = generationName (generationForward (snd l3r21FixedMaps) selected)
    rawForward (MkRegistrationGeneration actor site) = Refl
l3r22R21MatchedDemandCells True stamp demanded = case l3r22R21ResolveDemand True stamp demanded of
  (peer ** (exact, mapped, _, _, _, _)) => (peer **
    (mapped, trans (rawBackward stamp) (cong generationName mapped), l3r22R21CellAtDemand True stamp demanded,
     l3r22R21CellAtDemand False peer (replace {p = \current => Elem current
       (l3r21DemandStamps {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
         (the (DecEq Nat) %search) (l3r11WordLiveEnvironment (the (DecEq Nat) %search) Z [] (l3r21RetainedWord False))
         (registry (DPair.fst (l3r21RetainedReach False))))} (sym exact) (l3r22R21DemandMember False))))
  where
    0 rawBackward : (selected : RegistrationGeneration Nat) ->
      renameBackward (fst l3r21FixedMaps) (generationName selected) = generationName (generationBackward (snd l3r21FixedMaps) selected)
    rawBackward (MkRegistrationGeneration actor site) = Refl
