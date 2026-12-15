module DGamma.CP5L3R16CrossedResidentBirthMatchRejected

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R12RawDiscardIndex
import DGamma.CP5L3R16CrossedActualA9ForcesStamp
import DGamma.CP5L3R16CrossedBirthAtTwo
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Keeping A9 and requiring a genuine historical match for the resident
||| birth 1@2 excludes these tapes: A9 fixes the target stamp, and any actual
||| birth there disagrees on the component. The right counter/index is free.
public export
0 l3r16CrossedResidentBirthMatchRejected : (mapping : RegistrationGenerationBijection Nat) ->
  GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True))) mapping ->
  {child, parent : Nat} -> {component : Component Void (const Unit) Unit Void} ->
  (birth : LocatedGeneratedRegistration child parent component (DPair.fst (DPair.snd (l3r7FixtureReach True)))) ->
  (rightIndex : RegistrationIndexState Nat) ->
  Not (RegistrationEventMatch mapping
    (registrationEventAt @{the (DecEq Nat) %search} 2
      (l3r12RawDiscardIndex (the (DecEq Nat) %search) 2 0 emptyRegistrationIndex (l3r7FixtureWord False))
      1 0 (l3r7FixtureComponent 1))
    (registrationEventAt @{the (DecEq Nat) %search} (registrationOrdinal birth) rightIndex child parent component))
l3r16CrossedResidentBirthMatchRejected mapping a9 birth (MkRegistrationIndexState live active counts removed) matched =
  distinct (trans (matchedComponent matched)
    (justInjective (cong readComponent (l3r16CrossedBirthAtTwo True birth
      (trans (sym (matchedChildGeneration matched)) (l3r16CrossedActualA9ForcesStamp mapping a9))))))
  where
    readComponent : Action Nat Void (const Unit) Unit Void -> Maybe (Component Void (const Unit) Unit Void)
    readComponent (OInsert _ _ component) = Just component
    readComponent _ = Nothing

    0 distinct : l3r7FixtureComponent 1 = l3r7FixtureComponent 2 -> Void
    distinct same = case cong (\program => length (componentProgram program)) same of Refl impossible
