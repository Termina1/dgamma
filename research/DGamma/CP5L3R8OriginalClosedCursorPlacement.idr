module DGamma.CP5L3R8OriginalClosedCursorPlacement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R5LocatedYield
import DGamma.CP5L3R7ClosedRegistrationInterval
import DGamma.CP5L3R7ClosedYieldTarget
import DGamma.CP5L3R8ActualBeginCursor
import DGamma.CP5L3R8ClosedCursorPlacement
import DGamma.CP5L3R8RetirementFromOwnSuffix
import DGamma.CP5L3R8YieldCursorAt
import DGamma.CP5L3R8YieldCursorReadback
import DGamma.Metatheory
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce placements from the classified ORIGINAL tape and checked
||| provenance. The native Begin fills the program, a real Insert preserves
||| the then-pending cursor, and discipline forces a later actual retirement.
export
0 l3r8OriginalClosedCursorPlacement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (tape : Transitions initial finalState) ->
  (premises : CanonicalizationPremises name key world error value protocol nameEq keyEq tape) ->
  {stamp : RegistrationGeneration name} ->
  (closed : DeletedGenerationClassification name key world error value nameEq tape stamp) ->
  L3R8ClosedCursorPlacement name key world error value protocol nameEq keyEq tape stamp closed
l3r8OriginalClosedCursorPlacement nameEq keyEq protocol tape premises closed =
  case l3r7ClosedRegistrationInterval nameEq keyEq protocol tape premises closed of
    (opening, _) => case l3r8ActualBeginCursor nameEq keyEq (deletedParent closed)
      (openingPreStart opening) (openingStart opening) LBeginTag
      (checkedActionProjects nameEq keyEq (LBegin (deletedParent closed)) (openingPreStart opening)
        (openingStart opening) LBeginTag (beginEquation (lastOpeningStep opening))) of
      (word ** atBegin) => case l3r8RetirementFromOwnSuffix nameEq keyEq protocol tape premises closed of
        (retirement ** placed) => MkL3R8ClosedCursorPlacement yielded opening word atBegin
          (l3r8YieldCursorReadback yielded (parentFoundAtYield yielded))
          (trans (l3r8YieldCursorReadback yielded (l3r7ClosedYieldTarget nameEq keyEq protocol tape premises closed))
            (sym (l3r8YieldCursorReadback yielded (parentFoundAtYield yielded)))) retirement placed
  where
    0 yielded : ParentRegistrationYield protocol nameEq (deletedParent closed) (deletedComponent closed)
      (registrationBefore (deletedOccurrence closed))
    yielded = l3r5LocatedYield protocol nameEq (deletedOccurrence closed) (replayProvenance (chainReplayCapital premises))
