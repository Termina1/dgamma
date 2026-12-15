module DGamma.CP5L3R43RetireAtStamp

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Existence of an actual generated Retire at the given stamp. The source
||| lookup and generation read both belong to the same physical occurrence.
public export
record L3R43RetireAtStamp
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name)
  {initial, finalState : SystemState name key value world error}
  (0 tape : Transitions initial finalState) (0 stamp : RegistrationGeneration name) where
  constructor MkL3R43RetireAtStamp
  0 retireActor : name
  0 retireOccurrence : LocatedActionOccurrence (ORetire retireActor) tape
  0 retireSource : Fiber name key value world error
  0 retireParent : name
  0 retireSourceRead : lookupFiber @{nameEq} retireActor (registry (actionBeforeState retireOccurrence)) = Just retireSource
  0 retireIsGenerated : fiberParent retireSource = ChildOf retireParent
  0 retireScanOrdinal : Nat
  0 retireScanLive : GenerationEnvironment name
  0 retirePrefixScan : GenerationTraceScan nameEq Z [] (beforeActionOccurrence retireOccurrence) retireScanOrdinal retireScanLive
  0 retireStampRead : lookupCurrentGeneration @{nameEq} retireActor retireScanLive = Just stamp
