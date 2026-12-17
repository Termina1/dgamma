module DGamma.CP5L3R48OpeningGeneration

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual scanner split at this Begin and its current birth. The
||| prefix begins with the empty scan and the suffix keeps the original
||| global ordinals; Begin itself does not change the live environment.
public export
record L3R48OpeningGeneration
  {name, key, world, error : Type} {value : key -> Type}
  {initial, finalState : SystemState name key value world error}
  (nameEq : DecEq name) (keyEq : DecEq key) (actor : name)
  {tape : Transitions initial finalState}
  (opening : LastOpeningResult name key world error value nameEq keyEq actor tape)
  (endSite : Nat) (endLive : GenerationEnvironment name) where
  constructor MkL3R48OpeningGeneration
  0 openingSite : Nat
  0 openingLive : GenerationEnvironment name
  0 openingStamp : RegistrationGeneration name
  0 openingPriorScan : GenerationTraceScan nameEq Z [] (traceBeforeLastOpening opening) openingSite openingLive
  0 openingSuffixScan : GenerationTraceScan nameEq (S openingSite) openingLive (traceAfterLastOpening opening) endSite endLive
  0 openingStampRead : lookupCurrentGeneration @{nameEq} actor openingLive = Just openingStamp
  0 openingStampedBirth : CurrentGenerationBirth name key world error value (traceBeforeLastOpening opening) actor openingStamp
