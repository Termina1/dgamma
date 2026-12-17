module DGamma.CP5L3R16CrossedDiscardedOne

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedExactDiscardRoster
import DGamma.CP5L3R11CrossedRegistrationLive
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| For every accepted CP3 tree on these originals, the childful 1@2 is
||| simultaneously current and discarded on both sides. Retire did not
||| remove it, and discarded is not a synonym for vestigial.
public export
0 l3r16CrossedDiscardedOne : (sideL, sideR : Bool) ->
  {historical : RegistrationGenerationBijection Nat} ->
  (registered : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) historical
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  ( lookupCurrentGeneration @{the (DecEq Nat) %search} 1 (leftFinalGenerations registered) = Just (MkRegistrationGeneration 1 2),
    Elem (MkRegistrationGeneration 1 2) (leftDeletedGenerations registered),
    lookupCurrentGeneration @{the (DecEq Nat) %search} 1 (rightFinalGenerations registered) = Just (MkRegistrationGeneration 1 2),
    Elem (MkRegistrationGeneration 1 2) (rightDeletedGenerations registered))
l3r16CrossedDiscardedOne sideL sideR {historical} registered =
  case l3r11CrossedRegistrationLive sideL sideR registered of
    (liveL, liveR) => case l3r11CrossedExactDiscardRoster sideL sideR historical
      (generationTraceCorrespondence registered) (MkRegistrationGeneration 1 2) of
      ((_, addL), (_, addR)) =>
        (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 1) liveL, addL (There Here),
         cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 1) liveR, addR (There Here))
