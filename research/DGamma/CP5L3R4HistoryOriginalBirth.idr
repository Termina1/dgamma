module DGamma.CP5L3R4HistoryOriginalBirth

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R4LocatedSelection
import DGamma.CP5O20DeletionRetainedBirthSpike
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Pull an arbitrary selected stamp's actual insertion back into the outer
||| source tape. Each intervening deletion's registration accounting keeps
||| the exact raw name, parent and component while reindexing the ordinal.
export
0 l3r4HistoryOriginalBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceFinal, targetFinal : SystemState name key value world error} ->
  {source : Transitions initial sourceFinal} -> {target : Transitions initial targetFinal} ->
  (derivation : ClosingFreeDeletionDerivation name key world error value protocol nameEq keyEq source target) ->
  (stamp : RegistrationGeneration name) ->
  L3R4LocatedSelection derivation stamp ->
  (parent : name ** component : Component key value world error **
   birth : LocatedGeneratedRegistration (generationName stamp) parent component source **
   registrationGeneration birth = stamp)
l3r4HistoryOriginalBirth (ClosingFreeDeletionDone trace) stamp selected = absurd selected
l3r4HistoryOriginalBirth {name} {key} {world} {error} {value}
  (ClosingFreeDeletionStep trace premises candidate step target rest) stamp selected =
    case selected of
      Left first =>
        case deletionGenerationClassified step stamp first of
          MkDeletedGenerationClassification parent component birth exact _ =>
            (parent ** component ** birth ** exact)
      Right (later ** (backwardExact, tail)) =>
        case l3r4HistoryOriginalBirth rest later tail of
          (parent ** component ** birth ** exact) =>
            readPulled (canonicalToOriginal (deletionRegistrationAccounting step) birth)
              (trans
                (sym (generationLeftInverse (deletionProducerGenerationRenaming (deletionProducerCapital step))
                  (registrationGeneration (canonicalToOriginal (deletionRegistrationAccounting step) birth))))
                (trans (cong (generationBackward (deletionProducerGenerationRenaming (deletionProducerCapital step)))
                       (o20DeletionRetainedBirthGeneration trace premises candidate step birth
                         (registrationGeneration (canonicalToOriginal (deletionRegistrationAccounting step) birth)) Refl))
                       (trans (cong (generationBackward (deletionProducerGenerationRenaming (deletionProducerCapital step))) exact)
                         backwardExact)))
  where
    0 readPulled : {child, parent : name} -> {component : Component key value world error} ->
      (birth : LocatedGeneratedRegistration child parent component trace) ->
      (0 exact : registrationGeneration birth = stamp) ->
      (owner : name ** item : Component key value world error **
       located : LocatedGeneratedRegistration (generationName stamp) owner item trace **
       registrationGeneration located = stamp)
    readPulled birth exact =
      replace {p = \generation => (owner : name ** item : Component key value world error **
        located : LocatedGeneratedRegistration (generationName generation) owner item trace **
        registrationGeneration located = generation)} exact (_ ** _ ** birth ** Refl)
