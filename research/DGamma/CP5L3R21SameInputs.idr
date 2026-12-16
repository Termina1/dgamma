module DGamma.CP5L3R21SameInputs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R12CertifyFullNative
import DGamma.CP5L3R12CertifyNativeSegment
import DGamma.CP5L3R12CheckedHead
import DGamma.CP5L3R12DiscardPlan
import DGamma.CP5L3R12FoldLeftNative
import DGamma.CP5L3R12FoldRightNative
import DGamma.CP5L3R12NativeDiscardSegment
import DGamma.CP5L3R12RawDiscardIndex
import DGamma.CP5L3R12UnconsCheckedWord
import DGamma.CP5L3R21CurrentFromRosters
import DGamma.CP5L3R21CurrentRows
import DGamma.CP5L3R21ExternalCorrespondence
import DGamma.CP5L3R21ExternalWord
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21LiveRootsFixed
import DGamma.CP5L3R21RegistrationEventMatch
import DGamma.CP5L3R21RegistrationPost
import DGamma.CP5L3R21RegistrationPrefix
import DGamma.CP5L3R21RegistrationTree
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21SurvivingEvent
import DGamma.CP5L3R21TreeReadback
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Genuine old CP3 same inputs with the original fixed raw and historical
||| maps, independently of A9 and the structurally certified selector.
public export
0 l3r21SameInputs :
  (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r21RetainedReach False))) (DPair.fst (DPair.snd (l3r21RetainedReach True))) **
    (generatedGenerationBijection inputs = snd l3r21FixedMaps,
      currentNameBijection (endpointRenaming inputs) = fst l3r21FixedMaps))
l3r21SameInputs = assemble l3r21RegistrationTree (fst l3r21TreeReadback) (fst (snd l3r21TreeReadback))
  where
    0 attach : (tree : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) (snd l3r21FixedMaps)
      (DPair.fst (DPair.snd (l3r21RetainedReach False))) (DPair.fst (DPair.snd (l3r21RetainedReach True)))) ->
      (current : CurrentEndpointRenaming (the (DecEq Nat) %search) (the (DecEq Void) %search) (snd l3r21FixedMaps)
        (DPair.fst (DPair.snd (l3r21RetainedReach False))) (DPair.fst (DPair.snd (l3r21RetainedReach True))) tree **
        currentNameBijection current = fst l3r21FixedMaps) ->
      (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (DPair.fst (DPair.snd (l3r21RetainedReach False))) (DPair.fst (DPair.snd (l3r21RetainedReach True))) **
        (generatedGenerationBijection inputs = snd l3r21FixedMaps,
          currentNameBijection (endpointRenaming inputs) = fst l3r21FixedMaps))
    attach tree (current ** fixed) = (MkSameOrchestrationModuloGenerated (snd l3r21FixedMaps)
      (fst l3r21ExternalCorrespondence) (snd l3r21ExternalCorrespondence) tree current ** (Refl, fixed))

    0 assemble : (tree : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) (snd l3r21FixedMaps)
      (DPair.fst (DPair.snd (l3r21RetainedReach False))) (DPair.fst (DPair.snd (l3r21RetainedReach True)))) ->
      (0 actualL : leftFinalGenerations tree =
        l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord False)) ->
      (0 actualR : rightFinalGenerations tree =
        l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord True)) ->
      (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (DPair.fst (DPair.snd (l3r21RetainedReach False))) (DPair.fst (DPair.snd (l3r21RetainedReach True))) **
        (generatedGenerationBijection inputs = snd l3r21FixedMaps,
          currentNameBijection (endpointRenaming inputs) = fst l3r21FixedMaps))
    assemble tree actualL actualR = attach tree
      (l3r21CurrentFromRosters {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        {nameEq = the (DecEq Nat) %search} {keyEq = the (DecEq Void) %search}
        {historical = snd l3r21FixedMaps}
        {left = DPair.fst (DPair.snd (l3r21RetainedReach False))} {right = DPair.fst (DPair.snd (l3r21RetainedReach True))}
        {rosterL = l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord False)}
        {rosterR = l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord True)}
        tree (fst l3r21FixedMaps) actualL actualR
        (fst l3r21LiveRootsFixed) (snd l3r21LiveRootsFixed) (fst l3r21CurrentRows) (snd l3r21CurrentRows))
