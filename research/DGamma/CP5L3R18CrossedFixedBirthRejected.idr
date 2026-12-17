module DGamma.CP5L3R18CrossedFixedBirthRejected

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureEndpoints
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R11CrossedOneNotVestigial
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R16CrossedDiscardedOne
import DGamma.CP5L3R17CrossedChildOneClean
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R18MatchedResidentBirth
import DGamma.CP5L3R18MatchedResidentComponents
import DGamma.CP5L3R18ResidentBirthDemand
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The bad input map is excluded by A's new upstream evidence, not by
||| requiring its endpoint clause. The classifier puts 1@2 in the discarded
||| list, but its actual child forces the demand at that very stamp.
public export
0 l3r18CrossedFixedBirthRejected :
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  Not (L3R18FixedBirthEvidence protocol (DPair.fst (l3r12CrossedSameInputs False True)))
l3r18CrossedFixedBirthRejected protocol = observed (l3r12CrossedSameInputs False True)
  where
    0 observed :
      (seen : (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True))) **
        (generatedGenerationBijection inputs = snd l3r7SiblingRenamings,
         currentNameBijection (endpointRenaming inputs) = fst l3r7SiblingRenamings))) ->
      Not (L3R18FixedBirthEvidence protocol (DPair.fst seen))
    observed (inputs ** (_, fixed)) births = case l3r16CrossedDiscardedOne False True (generatedRegistrationTree inputs) of
      (current, _, _, _) => case l3r17CrossedChildOneClean False of
        (table ** found) => case (l3r7FixtureEndpoints False, l3r7FixtureEndpoints True) of
          ((_, _, _, _, _, leftOne, _, different), (_, _, _, _, _, _, rightTwo, _)) =>
            different (justInjective (trans (sym leftOne) (trans
              (l3r18MatchedResidentComponents (forwardBirths births 1 2 0
                (MkFiber (l3r7FixtureComponent 1) (ChildOf 0) True table (Inactive Nothing))
                current found Refl (l3r11CrossedOneNotVestigial False)))
              (trans (cong (\n => map fiberComponent
                (lookupFiber @{the (DecEq Nat) %search} n (registry (DPair.fst (l3r7FixtureReach True)))))
                (cong (\raw => renameForward raw 1) fixed)) rightTwo))))
