module DGamma.CP5L3R48InstalledGenerationFold

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R48InstalledGenerationHop
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Generation lookup is constant across the exact scan of any continuously
||| installed segment, irrespective of interleaving or name reuse elsewhere.
public export
0 l3r48InstalledGenerationFold :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} ->
  {tape : Transitions first last} -> {site, endSite : Nat} ->
  {live, endLive : GenerationEnvironment name} ->
  InstalledTrace name key world error value nameEq keyEq actor tape ->
  GenerationTraceScan nameEq site live tape endSite endLive ->
  lookupCurrentGeneration @{nameEq} actor endLive = lookupCurrentGeneration @{nameEq} actor live
l3r48InstalledGenerationFold (InstalledEnd _) GenerationTraceScanEnd = Refl
l3r48InstalledGenerationFold {nameEq} {keyEq} {actor} {site} {live}
    (InstalledStep {first} {middle} action tag checked rest sourceInstalled later)
    (GenerationTraceScanStep _ _ scan) =
  trans (l3r48InstalledGenerationFold later scan)
    (l3r48InstalledGenerationHop nameEq keyEq actor site live action tag first middle checked sourceInstalled
      (installedTraceStart later))
