module DGamma.CP5L3R43ParentAtBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the parent immediately before this literal child insertion.
||| The scan starts at zero with no stamps and runs on its own actual prefix.
public export
record L3R43ParentAtBirth
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name)
  {initial, finalState : SystemState name key value world error}
  {tape : Transitions initial finalState} {child, parent : name}
  {component : Component key value world error}
  (0 birth : LocatedGeneratedRegistration child parent component tape) where
  constructor MkL3R43ParentAtBirth
  0 parentScanOrdinal : Nat
  0 parentScanLive : GenerationEnvironment name
  0 parentPrefixScan : GenerationTraceScan nameEq Z [] (beforeRegistration birth) parentScanOrdinal parentScanLive
  0 parentBirthStamp : RegistrationGeneration name
  0 parentStampRead : lookupCurrentGeneration @{nameEq} parent parentScanLive = Just parentBirthStamp
