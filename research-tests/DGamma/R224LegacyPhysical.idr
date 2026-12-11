module DGamma.R224LegacyPhysical

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R222MacroOccurrence
import DGamma.R224LegacyCoordinates
import DGamma.Core
import Decidable.Equality
import Data.Nat

%default total
%unbound_implicits off

||| Backward uses the actual old source occurrence, not a reconstruction
||| selected by equality of its label.
export
0 legacyBackwardImage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {target : Transitions first targetLast} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action target) ->
  MacroImage name key world error value id (renameBackward (legacyChainCoordinates chain))
    {source = target} {target = source} hit
legacyBackwardImage chain {action} hit = MkMacroImage action
  (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit)
  (sym (macroActionIdentity action)) (legacyChainOriginOrdinal chain hit)
  (replayActionTagPreserved (finiteDerivationOccurrenceCorrespondence chain) hit)
