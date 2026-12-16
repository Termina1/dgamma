module DGamma.CP5L3R8ClosedCursorPlacement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R8YieldCursorAt
import DGamma.Metatheory
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Executed opening, pre/post insertion observations and a native later
||| retirement at ONE classified birth. The words are read from the
||| archived original states; a pending head is not a consumed callback.
public export
record L3R8ClosedCursorPlacement
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error) (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, finalState : SystemState name key value world error}
  (tape : Transitions initial finalState) (stamp : RegistrationGeneration name)
  (closed : DeletedGenerationClassification name key world error value nameEq tape stamp) where
  constructor MkL3R8ClosedCursorPlacement
  locatedYield : ParentRegistrationYield protocol nameEq (deletedParent closed) (deletedComponent closed)
    (registrationBefore (deletedOccurrence closed))
  actualOpening : LastOpeningResult name key world error value nameEq keyEq (deletedParent closed)
    (beforeRegistration (deletedOccurrence closed))
  openingTagWord : List (Maybe Nat)
  0 openedAtFullWord : l3r8YieldCursorAt nameEq (deletedParent closed) (openingStart actualOpening) = Just (openingTagWord, openingTagWord)
  0 sourceCursorExact : l3r8YieldCursorAt nameEq (deletedParent closed) (registrationBefore (deletedOccurrence closed)) =
    Just (map registrationYieldTag (componentProgram (fiberComponent (parentFiberAtYield locatedYield))),
      Just (yieldTag locatedYield) :: map registrationYieldTag (sourceContinuation locatedYield))
  0 targetCursorExact : l3r8YieldCursorAt nameEq (deletedParent closed) (registrationAfter (deletedOccurrence closed)) =
    l3r8YieldCursorAt nameEq (deletedParent closed) (registrationBefore (deletedOccurrence closed))
  actualRetirement : LocatedActionOccurrence (ORetire (generationName stamp)) tape
  0 retirementAfterBirth : LT (generationBirthOrdinal stamp) (locatedActionOrdinal actualRetirement)
