module DGamma.L2R111CertifiedPayloadWhole

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R108EmptyPayload
import DGamma.L2R108ReachedCore
import DGamma.L2R109WholeRelocation
import DGamma.L2R110CertifiedWholeRelocation

%default total
%unbound_implicits off

||| All native whole and scanner observations refer to one returned tape.
||| Retain the original selected head and the full empty payload witness.
public export
record CertifiedPayloadWhole {name, key, world, error : Type} {value : key -> Type}
    (ne : DecEq name) (ke : DecEq key) (0 initialName : DecEq name) (0 initialKey : DecEq key)
    {0 a, z : SystemState name key value world error} {0 tape : Transitions a z} {0 k : Nat}
    (owner, child, root : name) (moving : Component key value world error)
    (birth : LocatedActionOccurrence (OInsert root Root moving) tape)
    (cut : PhysicalCut (beforeActionOccurrence birth) k)
    (0 beforeBirth : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth))
    (0 orig : DGamma.CP3.AvailabilityTrace name key world error value tape) where
  constructor ReachedCertifiedPayloadWhole
  certificate : CertifiedWholeRelocation ne ke initialName initialKey owner child root moving birth cut beforeBirth orig
  0 certifiedOriginalHead : (site : LocatedActionOccurrence (OInsert child (ChildOf owner)
    (selectedChild (movedCore (relocation certificate)))) (cutSuffix cut) ** locatedActionOrdinal site = 0)
  0 certifiedSelectedEmpty : EmptyPayload (selectedChild (movedCore (relocation certificate)))
