module DGamma.CP5L3R9CrossedReplayWord

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureReach
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Diagnostic proposed deletion images, as subsequences of the *native*
||| L3R7 tapes. First drop actor 1's lifecycle and child 3's birth/retire.
||| The terminal image retains only the original root Insert and Retire.
||| This projection does not license a DeletionChainStep.
public export
0 l3r9CrossedReplayWord : (afterRoot : Bool) -> (order : Bool) -> List (Action Nat Void (const Unit) Unit Void)
l3r9CrossedReplayWord afterRoot order = scan Z (DPair.fst (DPair.snd (l3r7FixtureReach order)))
  where
    0 keep : Nat -> Bool
    keep site = case afterRoot of
      False => not (listMember @{the (DecEq Nat) %search} site [7, 8, 9, 10, 11, 14, 15])
      True => listMember @{the (DecEq Nat) %search} site [0, 16]

    0 scan : {first, finalState : SystemState Nat Void (const Unit) Unit Void} ->
      Nat -> Transitions first finalState -> List (Action Nat Void (const Unit) Unit Void)
    scan site NoTransitions = []
    scan site (MoreTransitions step rest) =
      if keep site then transitionAction step :: scan (S site) rest else scan (S site) rest
