module DGamma.CP5L3R44R21MovedQuery

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R21FinalGuards
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21InputTreeReadback
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21SameInputs
import DGamma.CP5L3R43PortableStaticCriterion
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R44R21Demand
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Actually query R21's generated row at the supplied nonidentity raw
||| image, and authenticate the two distinct physical birth stamps. This
||| returns the portable packet, not an R36 retirement-bit equality.
public export
0 l3r44R21MovedQuery :
  (criterion : L3R43PortableStaticCriterion (DPair.fst l3r21SameInputs) 1 2 **
    (registrationGeneration (nativeBirthL criterion) = MkRegistrationGeneration 1 3,
     registrationGeneration (nativeBirthR criterion) = MkRegistrationGeneration 2 5))
l3r44R21MovedQuery = case l3r21InputTreeReadback of
  (rosterL, rosterR, emptyL, _) => consume (DPair.fst l3r21SameInputs) l3r44R21Demand
    (trans (cong (\raw => renameForward raw 1) (snd (DPair.snd l3r21SameInputs))) Refl)
    (trans (cong (lookupCurrentGeneration @{DecNat} 1) rosterL) Refl)
    (trans (cong (lookupCurrentGeneration @{DecNat} 2) rosterR) Refl) emptyL
  where
    DecNat : DecEq Nat
    DecNat = %search

    Row : Type
    Row = Fiber Nat Void (const Unit) Unit Void

    0 consume : (inputs : SameOrchestrationModuloGenerated DecNat (the (DecEq Void) %search)
      (DPair.fst (DPair.snd (l3r21RetainedReach False))) (DPair.fst (DPair.snd (l3r21RetainedReach True)))) ->
      L3R43PortableStaticDemand inputs -> renameForward (currentNameBijection (endpointRenaming inputs)) 1 = 2 ->
      lookupCurrentGeneration @{DecNat} 1 (leftFinalGenerations (generatedRegistrationTree inputs)) = Just (MkRegistrationGeneration 1 3) ->
      lookupCurrentGeneration @{DecNat} 2 (rightFinalGenerations (generatedRegistrationTree inputs)) = Just (MkRegistrationGeneration 2 5) ->
      leftDeletedGenerations (generatedRegistrationTree inputs) = [] ->
      (criterion : L3R43PortableStaticCriterion inputs 1 2 **
        (registrationGeneration (nativeBirthL criterion) = MkRegistrationGeneration 1 3,
         registrationGeneration (nativeBirthR criterion) = MkRegistrationGeneration 2 5))
    consume inputs demand image currentL currentR emptyL = case l3r21FinalGuards False of
      (_, _, _, row) => case inspect _ Refl row of
        criterion => (criterion ** (justInjective (trans (sym (nativeCurrentL criterion)) currentL),
          justInjective (trans (sym (nativeCurrentR criterion)) currentR)))
      where
        0 inspect : (seen : Maybe Row) ->
          lookupFiber @{DecNat} 1 (registry (DPair.fst (l3r21RetainedReach False))) = seen ->
          map (\fiber => (fiberParent fiber, retired fiber, fiberComponent fiber)) seen =
            Just (ChildOf 0, False, l3r7FixtureComponent 3) -> L3R43PortableStaticCriterion inputs 1 2
        inspect Nothing _ Refl impossible
        inspect (Just cell) found row = replace {p = \actor => L3R43PortableStaticCriterion inputs 1 actor} image
          (portableFromLeft demand 1 (MkRegistrationGeneration 1 3) currentL cell found 0
            (cong fst (justInjective row)) (\exception => uninhabited
              (replace {p = Elem (vestigialGeneration exception)} emptyL (vestigialBirthDiscarded exception))))
