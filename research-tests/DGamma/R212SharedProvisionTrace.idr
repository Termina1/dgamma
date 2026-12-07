module DGamma.R212SharedProvisionTrace

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.Unified
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import Data.Bool
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Root4 has no callback, dependency or declared provision. Root0 uses the
||| existing R174 tagged parent, which licenses the ServiceA child1.
public export
r212BareActor : Component ToyKey ToyValue ToyRuntime String
r212BareActor = MkComponent toyEmptySpec toyEmptySpec []
