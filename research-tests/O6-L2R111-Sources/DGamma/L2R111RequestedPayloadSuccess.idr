module DGamma.L2R111RequestedPayloadSuccess

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R108ReachedCore
import DGamma.L2R109WholeRelocation
import DGamma.L2R110CertifiedWholeRelocation
import DGamma.L2R111CertifiedPayloadWhole

%default total
%unbound_implicits off

||| Necessity, not a sufficient compatibility test. Every location of the
||| same raw Child on the original tape gives the same necessary query slot.
public export
record RequestedPayloadSuccess {name, key, world, error : Type} {value : key -> Type}
    (ne : DecEq name) (ke : DecEq key) (0 initialName : DecEq name) (0 initialKey : DecEq key)
    {0 a, z : SystemState name key value world error} {0 tape : Transitions a z} {0 slot : Nat}
    (owner, child : name) (hit : RootBirthAt tape slot) (five : FiveBeforeBirth hit)
    (0 orig : DGamma.CP3.AvailabilityTrace name key world error value tape) where
  constructor ReachedRequestedPayload
  landed : CertifiedPayloadWhole ne ke initialName initialKey owner child (birthRoot hit) (birthComponent hit)
    (rootOccurrence hit) (observedCut five) (preBirthTrail hit) orig
  0 originalSelectedChild : LocatedActionOccurrence (OInsert child (ChildOf owner)
    (selectedChild (movedCore (relocation (certificate landed))))) tape
  0 childStartsCut : locatedActionOrdinal originalSelectedChild = predecessorOrdinal five
  0 queryAfterSelected : slot = locatedActionOrdinal originalSelectedChild + 5
  0 necessaryAtAnyChildBirth : (parent : Parent name) -> (comp : Component key value world error) ->
    (other : LocatedActionOccurrence (OInsert child parent comp) tape) -> slot = locatedActionOrdinal other + 5
