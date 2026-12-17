module DGamma.L2R111PayloadWhole

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R108EmptyPayload
import DGamma.L2R108ReachedCore
import DGamma.L2R109OriginalSuffixGrammar
import DGamma.L2R109WholeRelocation

%default total
%unbound_implicits off

||| Native whole result plus original grammar from the one successful
||| recognizer, and the selected-child provenance sealed by the core.
public export
record PayloadWhole {name, key, world, error : Type} {value : key -> Type}
    {0 a, z : SystemState name key value world error} {0 original : Transitions a z} {0 k : Nat}
    (owner, child, root : name) (moving : Component key value world error)
    (birth : LocatedActionOccurrence (OInsert root Root moving) original)
    (cut : PhysicalCut (beforeActionOccurrence birth) k)
    (0 prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)) where
  constructor ReachedPayloadWhole
  nativeWhole : WholeRelocation owner child root moving birth cut prior
  0 recognizedGrammar : OriginalSuffixGrammar (afterActionOccurrence birth)
  0 originalWholeCoreHead : (site : LocatedActionOccurrence (OInsert child (ChildOf owner) (selectedChild (movedCore nativeWhole))) (cutSuffix cut) **
    locatedActionOrdinal site = 0)
  0 wholeSelectedEmpty : EmptyPayload (selectedChild (movedCore nativeWhole))
