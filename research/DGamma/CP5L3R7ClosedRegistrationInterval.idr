module DGamma.CP5L3R7ClosedRegistrationInterval

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R5LocatedYield
import DGamma.CP5L3R7FirstCloseAfterWitness
import DGamma.CP5L3R7YieldInstalled
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Slice the ORIGINAL tape at the classified Insert. Both boundaries of the
||| parent's live interval are recovered: the last Begin on the physical
||| prefix and the first Unload on the suffix starting at the Insert itself.
export
0 l3r7ClosedRegistrationInterval :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (premises : CanonicalizationPremises name key world error value protocol nameEq keyEq trace) ->
  {generation : RegistrationGeneration name} ->
  (closed : DeletedGenerationClassification name key world error value nameEq trace generation) ->
  (LastOpeningResult name key world error value nameEq keyEq (deletedParent closed)
      (beforeRegistration (deletedOccurrence closed)),
   FirstClosingResult name key world error value nameEq keyEq (deletedParent closed)
      (MoreTransitions (registrationTransition (deletedOccurrence closed))
        (afterRegistration (deletedOccurrence closed))))
l3r7ClosedRegistrationInterval {name} {key} {world} {error} {value}
  nameEq keyEq protocol {initial} trace premises closed =
    atCut (deletedOccurrence closed) (deletedParentEpisodeCloses closed)
  where
    0 atCut : {child, parent : name} -> {component : Component key value world error} ->
      (birth : LocatedGeneratedRegistration child parent component trace) ->
      (0 unload : ActionOccurs (LUnload parent) (afterRegistration birth)) ->
      (LastOpeningResult name key world error value nameEq keyEq parent (beforeRegistration birth),
       FirstClosingResult name key world error value nameEq keyEq parent
         (MoreTransitions (registrationTransition birth) (afterRegistration birth)))
    atCut birth unload =
      endpoints birth unload
        (l3r7YieldInstalled (l3r5LocatedYield protocol nameEq birth
          (replayProvenance (chainReplayCapital premises))))
        (alignedAppendSplit (beforeRegistration birth)
          (MoreTransitions (registrationTransition birth) (afterRegistration birth))
          (replace {p = AlignedTransitions name key world error value nameEq keyEq}
            (sym (registrationDecomposition birth)) (replayAligned (chainReplayCapital premises))))
      where
        0 endpoints : (occurrence : LocatedGeneratedRegistration child parent component trace) ->
          (0 later : ActionOccurs (LUnload parent) (afterRegistration occurrence)) ->
          (0 parentInstalled : installedAt @{nameEq} parent (registrationBefore occurrence) = True) ->
          (0 sides :
            (AlignedTransitions name key world error value nameEq keyEq (beforeRegistration occurrence),
             AlignedTransitions name key world error value nameEq keyEq
               (MoreTransitions (registrationTransition occurrence) (afterRegistration occurrence)))) ->
          (LastOpeningResult name key world error value nameEq keyEq parent (beforeRegistration occurrence),
           FirstClosingResult name key world error value nameEq keyEq parent
             (MoreTransitions (registrationTransition occurrence) (afterRegistration occurrence)))
        endpoints occurrence later parentInstalled (atLeft, atRight) =
          (extractLastOpening nameEq keyEq parent (beforeRegistration occurrence) atLeft
             (emptyRegistryUninstalled nameEq parent initial (replayInitialEmpty (chainReplayCapital premises)))
             parentInstalled,
           l3r7FirstCloseAfterWitness nameEq keyEq parent
             (MoreTransitions (registrationTransition occurrence) (afterRegistration occurrence))
             atRight parentInstalled
             (ActionOccursLater (registrationTransition occurrence) (afterRegistration occurrence) later))
