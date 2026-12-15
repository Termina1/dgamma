module DGamma.CP5L3R37ControlsAtSwappedRosters

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R37BilateralControls
import DGamma.CP5L3R37CrossedRetirementSelection
import DGamma.CP5L3R37SelectControlFromRoster
import DGamma.CP5L3R37StampedControl
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Telescope for the checked R13 observations. Unlike A9 this selection
||| may move the last two physical occurrences past one another.
public export
0 l3r37ControlsAtSwappedRosters :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  {atA, atB, atC : Nat} -> {a, b, c : (Bool, RegistrationGeneration name)} ->
  l3r13ControlRoster nameEq Z [] tapeL = [(atA, a), (atB, b), (atC, c)] ->
  l3r13ControlRoster nameEq Z [] tapeR = [(atA, a), (atB, c), (atC, b)] ->
  L3R37BilateralControls nameEq tapeL tapeR identityRegistrationGenerationBijection
l3r37ControlsAtSwappedRosters {nameEq} {tapeL} {tapeR} readL readR = MkL3R37BilateralControls
  (l3r37SelectControlFromRoster id (select readL readR)) (l3r37SelectControlFromRoster id (select readR readL))
  where
    0 select : {source, peer : List (Nat, Bool, RegistrationGeneration name)} ->
      {atA, atB, atC : Nat} -> {a, b, c : (Bool, RegistrationGeneration name)} ->
      source = [(atA, a), (atB, b), (atC, c)] -> peer = [(atA, a), (atB, c), (atC, b)] ->
      (row : (Nat, Bool, RegistrationGeneration name)) -> Elem row source ->
      (site : Nat ** Elem (site, fst (snd row), snd (snd row)) peer)
    select sourceExact peerExact (_, (_, _)) member =
      case l3r37CrossedRetirementSelection (replace {p = Elem _} sourceExact member) of
        (site ** found) => (site ** replace {p = Elem _} (sym peerExact) found)
