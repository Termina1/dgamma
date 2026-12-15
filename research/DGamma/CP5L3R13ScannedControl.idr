module DGamma.CP5L3R13ScannedControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R13ControlHeadWitness
import Decidable.Equality

%default total
%unbound_implicits off

||| A cut in a single native suffix, keeping its actual scan from an arbitrary
||| prefix index and the exact physical ordinal of the resulting head.
public export
record L3R13ScannedControl
  (name, key, world, error : Type) (value : key -> Type) (nameEq : DecEq name)
  {first, end : SystemState name key value world error}
  (start : Nat) (live : GenerationEnvironment name) (tape : Transitions first end)
  (row : (Nat, Bool, RegistrationGeneration name)) where
  constructor L3R13ScannedAt
  scannedAction : Action name key value world error
  scannedCut : LocatedActionOccurrence scannedAction tape
  scannedSite : Nat
  scannedLive : GenerationEnvironment name
  0 scannedPrefix : GenerationTraceScan nameEq start live (beforeActionOccurrence scannedCut) scannedSite scannedLive
  0 scannedOrdinal : scannedSite = start + locatedActionOrdinal scannedCut
  scannedHead : L3R13ControlHeadWitness nameEq scannedSite scannedLive (actionBeforeState scannedCut) scannedAction row
