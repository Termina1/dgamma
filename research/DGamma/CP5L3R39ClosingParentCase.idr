module DGamma.CP5L3R39ClosingParentCase

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R23ClosingCut
import Decidable.Equality

%default total
%unbound_implicits off

||| The exact two discarded births and the necessary and sufficient
||| equation for their raw parents to correspond. The equation itself
||| is not a field, nor is either raw equality.
public export
record L3R39ClosingParentCase
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (history : RegistrationGenerationBijection name) (raw : NameBijection name)
  {0 firstL, endL, firstR, endR : SystemState name key value world error}
  (0 tapeL : Transitions firstL endL) (0 tapeR : Transitions firstR endR)
  (0 childL, parentL, childR, parentR : name)
  (0 componentL, componentR : Component key value world error) (0 siteL, siteR : Nat) where
  constructor MkL3R39ClosingParentCase
  0 closingL : L3R23ClosingCut nameEq tapeL childL parentL componentL siteL
  0 closingR : L3R23ClosingCut nameEq tapeR childR parentR componentR siteR
  0 closingParentCoordinates :
    generationForward history (activationParentGeneration (deletedActivation (closureAtBirth closingL))) =
      activationParentGeneration (deletedActivation (closureAtBirth closingR)) ->
    (renameForward raw parentL = parentR, renameBackward raw parentR = parentL)
  0 closingParentNecessaryForward : renameForward raw parentL = parentR ->
    generationForward history (activationParentGeneration (deletedActivation (closureAtBirth closingL))) =
      activationParentGeneration (deletedActivation (closureAtBirth closingR))
  0 closingParentNecessaryBackward : renameBackward raw parentR = parentL ->
    generationForward history (activationParentGeneration (deletedActivation (closureAtBirth closingL))) =
      activationParentGeneration (deletedActivation (closureAtBirth closingR))
