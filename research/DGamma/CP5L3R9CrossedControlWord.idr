module DGamma.CP5L3R9CrossedControlWord

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureReach
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Diagnostic only on the two existing L3R7 tapes: read all physical
||| generated retirement/removal triples (site, removal?, current stamp).
||| This is not a scanner for acceptance of discarded registrations.
public export
0 l3r9CrossedControlWord : (order : Bool) -> List (Nat, Bool, RegistrationGeneration Nat)
l3r9CrossedControlWord order = walk Z [] (DPair.fst (DPair.snd (l3r7FixtureReach order)))
  where
    0 atEdge : (site : Nat) -> (live : GenerationEnvironment Nat) ->
      (source : SystemState Nat Void (const Unit) Unit Void) ->
      (owner : Nat) -> (removal : Bool) -> List (Nat, Bool, RegistrationGeneration Nat)
    atEdge site live source owner removal =
      case lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} owner (registry source) of
        Nothing => []
        Just fiber => case fiberParent fiber of
          Root => []
          ChildOf _ => case lookupCurrentGeneration @{the (DecEq Nat) %search} owner live of
            Nothing => []
            Just stamp => [(site, removal, stamp)]

    0 walk : {first, last : SystemState Nat Void (const Unit) Unit Void} ->
      Nat -> GenerationEnvironment Nat -> Transitions first last -> List (Nat, Bool, RegistrationGeneration Nat)
    walk site live NoTransitions = []
    walk site live (MoreTransitions {first} step rest) =
      headWord (transitionAction step) ++ walk (S site)
        (advanceGenerationEnvironment @{the (DecEq Nat) %search} site (transitionAction step) live) rest
      where
        0 headWord : Action Nat Void (const Unit) Unit Void -> List (Nat, Bool, RegistrationGeneration Nat)
        headWord (ORetire owner) = atEdge site live first owner False
        headWord (ORemove owner) = atEdge site live first owner True
        headWord _ = []
