module DGamma.CP5L3R44R16OneQuery

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedOneNotVestigial
import DGamma.CP5L3R11CrossedRegistrationLive
import DGamma.CP5L3R16CrossedIdentityInputs
import DGamma.CP5L3R16CrossedInactiveReadback
import DGamma.CP5L3R16ExpectedInactive
import DGamma.CP5L3R16ReadCleanInactive
import DGamma.CP5L3R43PortableStaticCriterion
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R44R16IdentityDemand
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Actually query childful actor 1 in the chosen source orientation.
||| Both selected portable birth coordinates are the genuine stamp 1@2.
public export
0 l3r44R16OneQuery : (fromRight : Bool) ->
  (criterion : L3R43PortableStaticCriterion (DPair.fst (l3r16CrossedIdentityInputs False True)) 1 1 **
    (registrationGeneration (nativeBirthL criterion) = MkRegistrationGeneration 1 2,
     registrationGeneration (nativeBirthR criterion) = MkRegistrationGeneration 1 2))
l3r44R16OneQuery fromRight = observe (DPair.fst (l3r16CrossedIdentityInputs False True))
  (snd (DPair.snd (l3r16CrossedIdentityInputs False True))) l3r44R16IdentityDemand fromRight
  where
    DecNat : DecEq Nat
    DecNat = %search

    0 observe :
      (inputs : SameOrchestrationModuloGenerated DecNat (the (DecEq Void) %search)
        (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))) ->
      currentNameBijection (endpointRenaming inputs) = identityNameBijection ->
      L3R43PortableStaticDemand inputs -> Bool ->
      (criterion : L3R43PortableStaticCriterion inputs 1 1 **
        (registrationGeneration (nativeBirthL criterion) = MkRegistrationGeneration 1 2,
         registrationGeneration (nativeBirthR criterion) = MkRegistrationGeneration 1 2))
    observe inputs fixed demand side = case l3r11CrossedRegistrationLive False True (generatedRegistrationTree inputs) of
      (rosterL, rosterR) => query side
        (trans (cong (lookupCurrentGeneration @{DecNat} 1) rosterL) Refl)
        (trans (cong (lookupCurrentGeneration @{DecNat} 1) rosterR) Refl)
      where
        PairAt : Nat -> Nat -> Type
        PairAt left right = L3R43PortableStaticCriterion inputs left right

        0 query : (fromRight : Bool) ->
          lookupCurrentGeneration @{DecNat} 1 (leftFinalGenerations (generatedRegistrationTree inputs)) = Just (MkRegistrationGeneration 1 2) ->
          lookupCurrentGeneration @{DecNat} 1 (rightFinalGenerations (generatedRegistrationTree inputs)) = Just (MkRegistrationGeneration 1 2) ->
          (criterion : PairAt 1 1 **
            (registrationGeneration (nativeBirthL criterion) = MkRegistrationGeneration 1 2,
             registrationGeneration (nativeBirthR criterion) = MkRegistrationGeneration 1 2))
        query fromRight currentL currentR = case select fromRight of
          criterion => (criterion **
            (justInjective (trans (sym (nativeCurrentL criterion)) currentL),
             justInjective (trans (sym (nativeCurrentR criterion)) currentR)))
          where
            0 select : Bool -> PairAt 1 1
            select False = case l3r16ReadCleanInactive
              (lookupFiber @{DecNat} 1 (registry (DPair.fst (l3r7FixtureReach False))))
              (l3r7FixtureComponent 1) (ChildOf 0) True (l3r16CrossedInactiveReadback False 1) of
                (table ** found) => replace {p = PairAt 1} (cong (\raw => renameForward raw 1) fixed)
                  (portableFromLeft demand 1 (MkRegistrationGeneration 1 2) currentL
                    (MkFiber (l3r7FixtureComponent 1) (ChildOf 0) True table (Inactive Nothing))
                    found 0 Refl (l3r11CrossedOneNotVestigial False))
            select True = case l3r16ReadCleanInactive
              (lookupFiber @{DecNat} 1 (registry (DPair.fst (l3r7FixtureReach True))))
              (l3r7FixtureComponent 1) (ChildOf 0) True (l3r16CrossedInactiveReadback True 1) of
                (table ** found) => replace {p = \actor => PairAt actor 1} (cong (\raw => renameBackward raw 1) fixed)
                  (portableFromRight demand 1 (MkRegistrationGeneration 1 2) currentR
                    (MkFiber (l3r7FixtureComponent 1) (ChildOf 0) True table (Inactive Nothing))
                    found 0 Refl (l3r11CrossedOneNotVestigial True))
