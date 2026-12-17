module DGamma.CP5L3R39NativeParentReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R39ClosingParentCase
import Decidable.Equality

%default total
%unbound_implicits off

||| Parent evidence at the actual endpoint cells of these exact births.
||| The retained result is the ordinary CP3 parent relation, not the full
||| endpoint relation. The closing result keeps its unresolved criterion.
public export
record L3R39NativeParentReadback
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (history : RegistrationGenerationBijection name) (raw : NameBijection name)
  {0 firstL, endL, firstR, endR : SystemState name key value world error}
  {0 tapeL : Transitions firstL endL} {0 tapeR : Transitions firstR endR}
  {0 childL, parentL, childR, parentR : name}
  {0 componentL, componentR : Component key value world error}
  (0 birthL : LocatedGeneratedRegistration childL parentL componentL tapeL)
  (0 birthR : LocatedGeneratedRegistration childR parentR componentR tapeR) where
  constructor MkL3R39NativeParentReadback
  0 finalCellL : Fiber name key value world error
  0 finalCellR : Fiber name key value world error
  0 finalReadL : lookupFiber @{nameEq} childL (registry endL) = Just finalCellL
  0 finalReadR : lookupFiber @{nameEq} childR (registry endR) = Just finalCellR
  0 finalOwnedL : fiberParent finalCellL = ChildOf parentL
  0 finalOwnedR : fiberParent finalCellR = ChildOf parentR
  0 finalParentOutcome : Either (ParentRelatedBy raw (fiberParent finalCellL) (fiberParent finalCellR))
    (L3R39ClosingParentCase nameEq history raw tapeL tapeR
      childL parentL childR parentR componentL componentR (registrationOrdinal birthL) (registrationOrdinal birthR))
