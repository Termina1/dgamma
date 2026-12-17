module DGamma.CP5L3R33LengthAdmission

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R32BirthLengthAt
import DGamma.CP5L3R32BirthLengthDemand
import DGamma.CP5L3R32FixedBirthLengths
import DGamma.CP5L3R32LocatedGeneratedBirth
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33BirthDemandAtRows
import DGamma.CP5L3R33LeftBirth
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R33RightBirth
import DGamma.CP5L3R33RootParents
import DGamma.CP5L3R33SameInputs
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Supply both width demands on precisely the genuine accepted CP3 input.
||| The same native empty birth payload is stronger than the length test,
||| but no relation between the two final cells is assumed.
public export
0 l3r33LengthAdmission :
  (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r21RetainedReach True))) (rightTape l3r33ActualFork) **
    (generatedGenerationBijection inputs = identityRegistrationGenerationBijection,
     currentNameBijection (endpointRenaming inputs) = identityNameBijection,
     L3R32FixedBirthLengths inputs))
l3r33LengthAdmission = case l3r33SameInputs of
  (input ** (historyId, rawId, leftRows, rightRows)) => case l3r33LeftBirth of
    (bornL ** compL) => case l3r33RightBirth of
      (bornR ** compR) => case l3r33RootParents of
        (rootL0, rootL4, rootR0, rootR4) => (input ** (historyId, rawId,
          admit input rawId leftRows rightRows bornL bornR (trans compL (sym compR)) rootL0 rootL4 rootR0 rootR4))
  where
    rows : GenerationEnvironment Nat
    rows = [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)]

    0 admit : {firstL, endL, firstR, endR : SystemState Nat Void (const Unit) Unit Void} ->
      {left : Transitions firstL endL} -> {right : Transitions firstR endR} ->
      (input : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search) left right) ->
      (0 identity : currentNameBijection (endpointRenaming input) = identityNameBijection) ->
      (0 liveL : leftFinalGenerations (generatedRegistrationTree input) = rows) ->
      (0 liveR : rightFinalGenerations (generatedRegistrationTree input) = rows) ->
      (bornL : L3R32LocatedGeneratedBirth Nat Void Unit Void (const Unit) left 2 (MkRegistrationGeneration 2 5)) ->
      (bornR : L3R32LocatedGeneratedBirth Nat Void Unit Void (const Unit) right 2 (MkRegistrationGeneration 2 5)) ->
      (0 component : birthComponent bornL = birthComponent bornR) ->
      (0 rootL0 : map fiberParent (lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} 0 (registry endL)) = Just Root) ->
      (0 rootL4 : map fiberParent (lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} 4 (registry endL)) = Just Root) ->
      (0 rootR0 : map fiberParent (lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} 0 (registry endR)) = Just Root) ->
      (0 rootR4 : map fiberParent (lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} 4 (registry endR)) = Just Root) ->
      L3R32FixedBirthLengths input
    admit input identity liveL liveR bornL bornR component rootL0 rootL4 rootR0 rootR4 =
      MkL3R32FixedBirthLengths
        (rewrite liveL in rewrite liveR in rewrite identity in
          l3r33BirthDemandAtRows bornL bornR component rootL0 rootL4)
        (rewrite liveR in rewrite liveL in rewrite identity in
          l3r33BirthDemandAtRows bornR bornL (sym component) rootR0 rootR4)
