module DGamma.CP5L3R11CrossedOneTwoOrdinaryRejected

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedOneTwoPrograms
import DGamma.CP5L3R11ObserveOrdinaryComponents
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Any ordinary relation between the two specified rows would preserve the
||| actual program lengths (2 and 1). The claim fixes the row coordinates;
||| it does not exclude other maps pairing 1 with a different endpoint row.
public export
0 l3r11CrossedOneTwoOrdinaryRejected : (sideL, sideR : Bool) -> (mapping : NameBijection Nat) ->
  MaybeFiberRelatedBy mapping
    (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach sideL))))
    (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      @{the (DecEq Nat) %search} 2 (registry (DPair.fst (l3r7FixtureReach sideR)))) -> Void
l3r11CrossedOneTwoOrdinaryRejected sideL sideR mapping related =
  different (trans (sym (fst (l3r11CrossedOneTwoPrograms sideL)))
    (trans (l3r11ObserveOrdinaryComponents program related) (snd (l3r11CrossedOneTwoPrograms sideR))))
  where
    program : Component Void (const Unit) Unit Void -> (Nat, List (Maybe Nat))
    program component = (length (componentProgram component), map registrationYieldTag (componentProgram component))

    0 different : the (Maybe (Nat, List (Maybe Nat))) (Just (2, [Just 2, Nothing])) = Just (1, [Nothing]) -> Void
    different Refl impossible
