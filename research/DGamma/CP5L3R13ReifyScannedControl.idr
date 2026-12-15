module DGamma.CP5L3R13ReifyScannedControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R13ControlHead
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13LiftScannedControl
import DGamma.CP5L3R13ReifyControlHead
import DGamma.CP5L3R13ScannedControl
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Membership selects the physical cut on the actual tape. The returned
||| scan is over precisely the prefix of that cut, starting at `site, live`.
public export
0 l3r13ReifyScannedControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (site : Nat) -> (live : GenerationEnvironment name) ->
  (tape : Transitions first end) -> {row : (Nat, Bool, RegistrationGeneration name)} ->
  Elem row (l3r13ControlRoster nameEq site live tape) ->
  L3R13ScannedControl name key world error value nameEq site live tape row
l3r13ReifyScannedControl nameEq site live NoTransitions Here impossible
l3r13ReifyScannedControl nameEq site live NoTransitions (There _) impossible
l3r13ReifyScannedControl {first} nameEq site live (MoreTransitions {middle} step rest) member =
  case splitMember (l3r13ControlHead nameEq site live first (transitionAction step)) member of
    Left selected => L3R13ScannedAt (transitionAction step)
      (MkLocatedActionOccurrence first middle NoTransitions step rest Refl Refl)
      site live GenerationTraceScanEnd (sym (plusZeroRightNeutral site))
      (l3r13ReifyControlHead nameEq site live first (transitionAction step) selected)
    Right selected => l3r13LiftScannedControl step rest
      (l3r13ReifyScannedControl nameEq (S site)
        (advanceGenerationEnvironment @{nameEq} site (transitionAction step) live) rest selected)
  where
    0 splitMember : {entry : Type} -> {chosen : entry} -> {suffix : List entry} ->
      (earlier : List entry) -> Elem chosen (earlier ++ suffix) -> Either (Elem chosen earlier) (Elem chosen suffix)
    splitMember [] at = Right at
    splitMember (_ :: earlier) Here = Left Here
    splitMember (_ :: earlier) (There later) = case splitMember earlier later of
      Left at => Left (There at)
      Right at => Right at
