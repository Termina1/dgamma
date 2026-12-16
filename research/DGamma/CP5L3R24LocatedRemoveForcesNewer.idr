module DGamma.CP5L3R24LocatedRemoveForcesNewer

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionGenerationUnique
import DGamma.CP5L3R13ScanOrdinal
import DGamma.CP5L3R23DropGenerationPrefix
import DGamma.CP5L3R24OlderStampCannotCrossRemove
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Any final generation at a removed raw name was born strictly after that
||| exact removal on this same tape. The final index is inherited from the
||| whole scan. This lemma works for either roots or generated registrations.
public export
0 l3r24LocatedRemoveForcesNewer :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} ->
  {site, last : Nat} -> {live, finalLive : GenerationEnvironment name} ->
  (child : name) -> (located : LocatedActionOccurrence (ORemove child) whole) ->
  GenerationTraceScan nameEq Z [] (beforeActionOccurrence located) site live ->
  GenerationTraceScan nameEq Z [] whole last finalLive ->
  (finalStamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} child finalLive = Just finalStamp ->
  LT (locatedActionOrdinal located) (generationBirthOrdinal finalStamp)
l3r24LocatedRemoveForcesNewer {nameEq} {site} {last} {live} {finalLive} child
  (MkLocatedActionOccurrence before afterState prior edge rest removes split) beforeScan full finalStamp finalFound =
    case isLTE (S site) (generationBirthOrdinal finalStamp) of
      Yes later => replace {p = \at => LT at (generationBirthOrdinal finalStamp)}
        (l3r13ScanOrdinal beforeScan) later
      No notLater => void (l3r24OlderStampCannotCrossRemove child finalStamp
        (generationTraceScanPreservesUnique nameEq beforeScan UniqueNil) (notLTEImpliesGT notLater) removes
        (l3r23DropGenerationPrefix beforeScan
          (replace {p = \trace => GenerationTraceScan nameEq Z [] trace last finalLive} (sym split) full)) finalFound)
