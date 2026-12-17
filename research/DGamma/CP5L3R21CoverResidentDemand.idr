module DGamma.CP5L3R21CoverResidentDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R18ResidentBirth
import DGamma.CP5L3R21DemandReadback
import DGamma.CP5L3R21DemandStamps
import DGamma.CP5L3R21ResidentOwnOpening
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedResident
import DGamma.CP5L3R21RetainedWord
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Consume membership in the actual final demand roster, not a supplied
||| raw-name case. Every demand of this pair owns its native stamped birth,
||| uninterrupted residence, and its own actual located Begin.
public export
0 l3r21CoverResidentDemand : (side : Bool) -> (stamp : RegistrationGeneration Nat) ->
  Elem stamp (l3r21DemandStamps {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    (the (DecEq Nat) %search) (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord side))
    (registry (DPair.fst (l3r21RetainedReach side)))) ->
  ( L3R18ResidentBirth l3r14CrossedProtocol (l3r21RetainedCursor side)
      (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord side))
      (generationName stamp) (generationBirthOrdinal stamp) 0 0 0 2 (l3r7FixtureComponent 3),
    (opening : LocatedActionOccurrence (LBegin (generationName stamp)) (cutTape (l3r21RetainedCursor side)) **
      locatedActionOrdinal opening = 8) )
l3r21CoverResidentDemand side stamp demanded = covered stamp
  (replace {p = Elem stamp} (l3r21DemandReadback side) demanded)
  where
    0 only : {item, head : RegistrationGeneration Nat} -> Elem item [head] -> item = head
    only Here = Refl
    only (There rest) = void (uninhabited rest)

    Need : RegistrationGeneration Nat -> Type
    Need selected =
      ( L3R18ResidentBirth l3r14CrossedProtocol (l3r21RetainedCursor side)
          (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord side))
          (generationName selected) (generationBirthOrdinal selected) 0 0 0 2 (l3r7FixtureComponent 3),
        (opening : LocatedActionOccurrence (LBegin (generationName selected)) (cutTape (l3r21RetainedCursor side)) **
          locatedActionOrdinal opening = 8) )

    0 covered : (selected : RegistrationGeneration Nat) ->
      Elem selected [MkRegistrationGeneration (if side then 2 else 1) (if side then 5 else 3)] -> Need selected
    covered selected member = case l3r21ResidentOwnOpening side of
      (_ ** _ ** (_, _, (opening ** (position, _)))) =>
        replace {p = Need} (sym (only member)) (l3r21RetainedResident side, (opening ** position))
