module DGamma.CP5L3R18CrossedClosingSiblingRows

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedExactDiscardRoster
import DGamma.CP5L3R11CrossedOneTwoParents
import DGamma.CP5L3R11CrossedRegistrationLive
import DGamma.CP5L3R18ClosingRow
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Both changes on the crossed bijection have actual eligible endpoints.
||| The restriction is certified even on sibling 2, which can be vestigial.
||| Child 3 is discarded too, but this certificate need not move it.
public export
0 l3r18CrossedClosingSiblingRows : (sideL, sideR : Bool) ->
  {historical : RegistrationGenerationBijection Nat} ->
  (registered : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) historical
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  ( L3R18ClosingRow (the (DecEq Nat) %search) (leftFinalGenerations registered)
      (leftDeletedGenerations registered) (DPair.fst (l3r7FixtureReach sideL)) 1,
    L3R18ClosingRow (the (DecEq Nat) %search) (rightFinalGenerations registered)
      (rightDeletedGenerations registered) (DPair.fst (l3r7FixtureReach sideR)) 1,
    L3R18ClosingRow (the (DecEq Nat) %search) (leftFinalGenerations registered)
      (leftDeletedGenerations registered) (DPair.fst (l3r7FixtureReach sideL)) 2,
    L3R18ClosingRow (the (DecEq Nat) %search) (rightFinalGenerations registered)
      (rightDeletedGenerations registered) (DPair.fst (l3r7FixtureReach sideR)) 2 )
l3r18CrossedClosingSiblingRows sideL sideR {historical} registered =
  case l3r11CrossedRegistrationLive sideL sideR registered of
    (liveL, liveR) => case l3r11CrossedExactDiscardRoster sideL sideR historical
      (generationTraceCorrespondence registered) (MkRegistrationGeneration 1 2) of
      ((_, addL1), (_, addR1)) => case l3r11CrossedExactDiscardRoster sideL sideR historical
        (generationTraceCorrespondence registered) (MkRegistrationGeneration 2 4) of
        ((_, addL2), (_, addR2)) => case (l3r11CrossedOneTwoParents sideL, l3r11CrossedOneTwoParents sideR) of
          ((parentL1, parentL2), (parentR1, parentR2)) =>
            ( pack _ 1 2 (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 1) liveL) (addL1 (There Here)) parentL1,
              pack _ 1 2 (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 1) liveR) (addR1 (There Here)) parentR1,
              pack _ 2 4 (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 2) liveL) (addL2 (There (There Here))) parentL2,
              pack _ 2 4 (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 2) liveR) (addR2 (There (There Here))) parentR2 )
  where
    0 pack : (end : SystemState Nat Void (const Unit) Unit Void) ->
      {live : GenerationEnvironment Nat} -> {discarded : List (RegistrationGeneration Nat)} ->
      (actor, ordinal : Nat) ->
      lookupCurrentGeneration @{the (DecEq Nat) %search} actor live = Just (MkRegistrationGeneration actor ordinal) ->
      Elem (MkRegistrationGeneration actor ordinal) discarded ->
      map (fiberParent {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void})
        (lookupFiber @{the (DecEq Nat) %search} actor (registry end)) = Just (ChildOf 0) ->
      L3R18ClosingRow (the (DecEq Nat) %search) live discarded end actor
    pack end actor ordinal stamp membership observed = see
      (lookupFiber @{the (DecEq Nat) %search} actor (registry end)) Refl observed
      where
        0 see : (row : Maybe (Fiber Nat Void (const Unit) Unit Void)) ->
          lookupFiber @{the (DecEq Nat) %search} actor (registry end) = row ->
          map (fiberParent {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}) row = Just (ChildOf 0) ->
          L3R18ClosingRow (the (DecEq Nat) %search) live discarded end actor
        see Nothing _ parentRead = case parentRead of Refl impossible
        see (Just cell) found parent = MkL3R18ClosingRow ordinal stamp membership 0 cell found (justInjective parent)
