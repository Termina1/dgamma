module DGamma.R224LegacyCoordinates

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.Core
import Decidable.Equality
import Data.Nat

%default total
%unbound_implicits off

||| The authentic two-slot classifier, evaluated in both directions. Its
||| inverse covers all natural coordinates, even those outside a trace.
export
0 legacyAdjacentInvolution : (point, n : Nat) ->
  fst (adjacentSwapOrdinalExhaustive point (fst (adjacentSwapOrdinalExhaustive point n))) = n
legacyAdjacentInvolution point n = sym
  (o19AdjacentSourceOrdinalExact point (fst (adjacentSwapOrdinalExhaustive point n)) n
    (o19AdjacentOrdinalSymmetric (snd (adjacentSwapOrdinalExhaustive point n))))

||| Swap the two coordinates at the authentic cut and nowhere else.
public export
legacyTransposeAt : Nat -> NameBijection Nat
legacyTransposeAt point = MkNameBijection
  (\n => fst (adjacentSwapOrdinalExhaustive point n))
  (\n => fst (adjacentSwapOrdinalExhaustive point n))
  (legacyAdjacentInvolution point) (legacyAdjacentInvolution point)

||| Forward follows the native node order. Backward follows its reverse;
||| neither projects or searches for an action label.
public export
legacyChainCoordinates :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {target : Transitions first targetLast} ->
  FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target ->
  NameBijection Nat
legacyChainCoordinates FiniteAdjacentSwapDone = identityNameBijection
legacyChainCoordinates (FiniteAdjacentSwapStep source earlier left right later orientation diamond result target tail) =
  composeNameBijection (legacyTransposeAt (transitionCount earlier)) (legacyChainCoordinates tail)

||| The old all-action origin fold really lands at the inverse coordinate.
||| Direction is important: the tail origin is read before this node's cut.
export
0 legacyChainOriginOrdinal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {target : Transitions first targetLast} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action target) ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit) =
    renameBackward (legacyChainCoordinates chain) (locatedActionOrdinal hit)
legacyChainOriginOrdinal FiniteAdjacentSwapDone hit = Refl
legacyChainOriginOrdinal
  (FiniteAdjacentSwapStep source earlier left right later orientation diamond result target tail) hit =
    atNode (replayActionOrigin (finiteDerivationOccurrenceCorrespondence tail) hit)
      (legacyChainOriginOrdinal tail hit)
  where
    0 atNode : (middle : LocatedActionOccurrence action (swappedTrace result)) ->
      locatedActionOrdinal middle = renameBackward (legacyChainCoordinates tail) (locatedActionOrdinal hit) ->
      locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence result) middle) =
        renameBackward (legacyTransposeAt (transitionCount earlier))
          (renameBackward (legacyChainCoordinates tail) (locatedActionOrdinal hit))
    atNode middle ordinal = trans
      (o19AdjacentSourceOrdinalExact (transitionCount earlier) (locatedActionOrdinal middle) _
        (operationalOrdinalRelation (swappedOccurrenceFold result) middle))
      (cong (renameBackward (legacyTransposeAt (transitionCount earlier))) ordinal)
