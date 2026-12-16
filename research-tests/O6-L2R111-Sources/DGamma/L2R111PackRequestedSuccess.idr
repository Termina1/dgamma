module DGamma.L2R111PackRequestedSuccess

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R108ReachedCore
import DGamma.L2R109WholeRelocation
import DGamma.L2R110CertifiedWholeRelocation
import DGamma.L2R111CertifiedPayloadWhole
import DGamma.L2R111SelectedOriginalOccurrence
import DGamma.L2R111RequestedPayloadSuccess

%default total
%unbound_implicits off

||| Take the actual selected original occurrence and width-five cut.
||| Raw insertion uniqueness identifies every alternative location of that
||| same raw Child with the one sealed by the successful move.
export
packRequestedSuccess : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, z : SystemState name key value world error} -> {0 tape : Transitions a z} -> {slot : Nat} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {owner, child : name} ->
  (hit : RootBirthAt tape slot) -> (five : FiveBeforeBirth hit) ->
  {0 orig : DGamma.CP3.AvailabilityTrace name key world error value tape} ->
  (0 unique : UniqueRawNameInsertions name key world error value initialName initialKey tape) ->
  CertifiedPayloadWhole ne ke initialName initialKey owner child (birthRoot hit) (birthComponent hit)
    (rootOccurrence hit) (observedCut five) (preBirthTrail hit) orig ->
  RequestedPayloadSuccess ne ke initialName initialKey owner child hit five orig
packRequestedSuccess {name} {key} {world} {error} {value} {tape} {slot} {owner} {child} hit five unique result =
  ReachedRequestedPayload result (fst original) (snd original) atQuery allChildBirths
  where
    0 chosen : Component key value world error
    chosen = selectedChild (movedCore (relocation (certificate result)))

    0 original : (site : LocatedActionOccurrence (OInsert child (ChildOf owner) chosen) tape **
      locatedActionOrdinal site = predecessorOrdinal five)
    original = selectedOriginalOccurrence (rootOccurrence hit) (observedCut five) result

    0 atQuery : slot = locatedActionOrdinal (fst original) + 5
    atQuery = trans (sym (rootAtSlot hit)) (trans (sym (ordinalDistance five)) (cong (+ 5) (sym (snd original))))

    0 allChildBirths : (parent : Parent name) -> (comp : Component key value world error) ->
      (other : LocatedActionOccurrence (OInsert child parent comp) tape) -> slot = locatedActionOrdinal other + 5
    allChildBirths parent comp other = trans atQuery
      (cong (+ 5) (uniqueInsertionPosition unique child (ChildOf owner) parent chosen comp (fst original) other))
