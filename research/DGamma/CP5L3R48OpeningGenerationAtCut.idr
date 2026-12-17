module DGamma.CP5L3R48OpeningGenerationAtCut

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R27SplitGenerationScan
import DGamma.CP5L3R48InstalledAppendPrefix
import DGamma.CP5L3R48InstalledGenerationFold
import DGamma.CP5L3R48OpeningGeneration
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the very same stamp at any physical suffix cut, even through
||| foreign registrations, without identifying raw names across reuse.
public export
0 l3r48OpeningGenerationAtCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {initial, middle, finalState : SystemState name key value world error} ->
  {tape : Transitions initial finalState} -> {endSite : Nat} -> {endLive : GenerationEnvironment name} ->
  {opening : LastOpeningResult name key world error value nameEq keyEq actor tape} ->
  (stamp : L3R48OpeningGeneration nameEq keyEq actor opening endSite endLive) ->
  (prior : Transitions (openingStart opening) middle) -> (later : Transitions middle finalState) ->
  appendTransitions prior later = traceAfterLastOpening opening ->
  (site : Nat ** live : GenerationEnvironment name **
    ( GenerationTraceScan nameEq (S (openingSite stamp)) (openingLive stamp) prior site live,
      GenerationTraceScan nameEq site live later endSite endLive,
      lookupCurrentGeneration @{nameEq} actor live = Just (openingStamp stamp) ))
l3r48OpeningGenerationAtCut {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {endSite} {endLive} {opening}
    stamp prior later split =
  case l3r27SplitGenerationScan prior later (replace
      {p = \segment => GenerationTraceScan nameEq (S (openingSite stamp)) (openingLive stamp) segment endSite endLive}
      (sym split) (openingSuffixScan stamp)) of
    (site ** live ** (_, scanPrior, scanLater)) =>
      (site ** live ** (scanPrior, scanLater,
        trans (l3r48InstalledGenerationFold
          (l3r48InstalledAppendPrefix prior later
            (replace {p = InstalledTrace name key world error value nameEq keyEq actor} (sym split) (afterOpeningInstalled opening))) scanPrior)
          (openingStampRead stamp)))
