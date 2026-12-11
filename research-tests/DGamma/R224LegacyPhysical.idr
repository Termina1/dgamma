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

||| Select forward on the real chain. Authenticate its payload at the exact
||| source slot by comparing its old origin with the supplied physical hit.
export
0 legacyForwardImage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {target : Transitions first targetLast} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action source) ->
  MacroImage name key world error value id (renameForward (legacyChainCoordinates chain))
    {source} {target} hit
legacyForwardImage {name} {key} {world} {error} {value} {first} {sourceLast} {targetLast}
  {source} {target} chain {action} hit =
    finish (o19ForwardFinitePhysical chain (locatedActionOrdinal hit) (physicalBound (o19LocatedPhysical hit)))
  where
    0 physicalBound : {a, b, c, d : SystemState name key value world error} ->
      {whole : Transitions a b} -> {step : Transition c d} -> {n : Nat} ->
      O19PhysicalAt step n whole -> LT n (transitionCount whole)
    physicalBound PhysicalHead = LTESucc LTEZero
    physicalBound (PhysicalTail there) = LTESucc (physicalBound there)

    0 compareOrigin : {label : Action name key value world error} ->
      (targetHit : LocatedActionOccurrence label target) -> (origin : LocatedActionOccurrence label source) ->
      (site : locatedActionOrdinal origin = locatedActionOrdinal hit) ->
      transitionTag (locatedTransition origin) = transitionTag (locatedTransition targetHit) ->
      (place : locatedActionOrdinal targetHit = renameForward (legacyChainCoordinates chain) (locatedActionOrdinal hit)) ->
      MacroImage name key world error value id (renameForward (legacyChainCoordinates chain))
        {source} {target} hit
    compareOrigin {label} targetHit origin site tag place =
      case o19SamePhysicalLabels
        (replace {p = \n => O19PhysicalAt (locatedTransition origin) n source} site (o19LocatedPhysical origin))
        (o19LocatedPhysical hit) of
        (sameAction, sameTag, _) => MkMacroImage label targetHit
          (trans (sym (locatedAction origin)) (trans sameAction (trans (locatedAction hit) (sym (macroActionIdentity action)))))
          place (trans (sym tag) sameTag)

    0 finish : O19ForwardPhysicalHit name key world error value (finiteDerivationOccurrenceCorrespondence chain)
      (locatedActionOrdinal hit) -> MacroImage name key world error value id
      (renameForward (legacyChainCoordinates chain)) {source} {target} hit
    finish (MkO19ForwardPhysicalHit _ (MkO19OccurrenceAt _ targetHit _) site) =
      compareOrigin targetHit (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) targetHit) site
        (replayActionTagPreserved (finiteDerivationOccurrenceCorrespondence chain) targetHit)
        (trans (sym (renameRightInverse (legacyChainCoordinates chain) (locatedActionOrdinal targetHit)))
          (cong (renameForward (legacyChainCoordinates chain)) (trans (sym (legacyChainOriginOrdinal chain targetHit)) site)))

||| Both directions are located in the original and the actual reached
||| dependent traces. The coordinate is a true inverse on all Nat.
export
0 legacyChainTransport :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {target : Transitions first targetLast} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  MacroOccurrenceTransport name key world error value identityNameBijection (legacyChainCoordinates chain) source target
legacyChainTransport chain = MkMacroOccurrenceTransport (legacyForwardImage chain) (legacyBackwardImage chain)
