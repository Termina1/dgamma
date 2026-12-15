module DGamma.CP5L3R22PairedNativeScan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22MatchDomains
import DGamma.CP5O20GlobalActivationHistorySpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Bundle chronological unilateral scanner projections with matching coverage
||| on those very lists. No equality to a separately produced event word is
||| needed to reach the original cuts of the returned pair.
public export
record L3R22PairedNativeScan
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (mapping : RegistrationGenerationBijection name)
  {firstL, finalL, firstR, finalR : SystemState name key value world error}
  (leftSite : Nat) (leftStart : RegistrationIndexState name)
  (left : Transitions firstL finalL) (leftEnd : RegistrationIndexState name)
  (rightSite : Nat) (rightStart : RegistrationIndexState name)
  (right : Transitions firstR finalR) (rightEnd : RegistrationIndexState name)
  (pendingL, pendingR : List (RegistrationEvent name key world error value)) where
  constructor MkL3R22PairedNativeScan
  leftEvents : List (RegistrationEvent name key world error value)
  rightEvents : List (RegistrationEvent name key world error value)
  0 nativeLeft : O20NativeActivationScan nameEq leftSite leftStart left leftEnd leftEvents
  0 nativeRight : O20NativeActivationScan nameEq rightSite rightStart right rightEnd rightEvents
  0 domains : L3R22MatchDomains mapping pendingL leftEvents pendingR rightEvents
