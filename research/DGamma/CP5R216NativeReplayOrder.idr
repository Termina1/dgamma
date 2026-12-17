module DGamma.CP5R216NativeReplayOrder

import DGamma.Core
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5R216ReleaseOrder
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

0 adjacentFirstComesFromSecond : (p : Nat) -> {from : Nat} -> AdjacentSwapOrdinalRelation p p from -> from = S p
adjacentFirstComesFromSecond p (AdjacentPrefixOrdinal before) = void (adjacentPrefixNotMovedRight before)
adjacentFirstComesFromSecond p AdjacentMovedRightOrdinal = Refl
adjacentFirstComesFromSecond p (AdjacentSuffixOrdinal after) = void (adjacentMovedRightNotSuffix after)

0 adjacentSecondComesFromFirst : (p : Nat) -> {from : Nat} -> AdjacentSwapOrdinalRelation p (S p) from -> from = p
adjacentSecondComesFromFirst p (AdjacentPrefixOrdinal before) = void (adjacentPrefixNotMovedLeft before)
adjacentSecondComesFromFirst p AdjacentMovedLeftOrdinal = Refl
adjacentSecondComesFromFirst p (AdjacentSuffixOrdinal after) = void (adjacentMovedLeftNotSuffix after)

export
0 samePhysicalOrdinalAction :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> (trace : Transitions first last) ->
  {a, b : Action name key value world error} ->
  (firstHit : LocatedActionOccurrence a trace) -> (secondHit : LocatedActionOccurrence b trace) ->
  locatedActionOrdinal firstHit = locatedActionOrdinal secondHit -> a = b
samePhysicalOrdinalAction {name} {key} {world} {error} {value} trace {a} {b} firstHit secondHit same =
  justInjective (trans (sym (rawClosingActionAtLocated name key world error value trace a firstHit))
    (trans (cong (\n => rawClosingActionAt name key world error value n trace) same)
      (rawClosingActionAtLocated name key world error value trace b secondHit)))

||| A source-local choice suffices: the selected native crossing cannot have
||| two removal labels. We use its actual ordinal permutation, not a purported
||| monotonicity of the backwards replay map on all occurrences.
export
0 nativeSwapPreservesRemoveOrder :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, lo, mid, hi, last : SystemState name key value world error} ->
  (source : Transitions first last) ->
  (prefixTrace : Transitions first lo) -> (left : Transition lo mid) -> (right : Transition mid hi) ->
  (suffix : Transitions hi last) -> (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (step : AdjacentSwapResult name key world error value protocol nameEq keyEq source prefixTrace left right suffix diamond) ->
  Either ((child : name) -> Not (transitionAction left = ORemove child)) ((child : name) -> Not (transitionAction right = ORemove child)) ->
  {a, b : name} -> (early : LocatedActionOccurrence (ORemove a) (swappedTrace step)) ->
  (late : LocatedActionOccurrence (ORemove b) (swappedTrace step)) ->
  LT (locatedActionOrdinal early) (locatedActionOrdinal late) ->
  LT (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence step) early))
     (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence step) late))
nativeSwapPreservesRemoveOrder {name} {key} {world} {error} {value} source prefixTrace left right suffix diamond step allowed {a} {b} early late ordered =
  adjacentOutsidePairStrict (transitionCount prefixTrace) _ _ _ _
    (operationalOrdinalRelation (swappedOccurrenceFold step) early)
    (operationalOrdinalRelation (swappedOccurrenceFold step) late) ordered exclude
  where
    0 exclude : (locatedActionOrdinal early = transitionCount prefixTrace, locatedActionOrdinal late = S (transitionCount prefixTrace)) -> Void
    exclude (earlyAt, lateAt) = case allowed of
      Left leftSafe => leftSafe b (samePhysicalOrdinalAction source
        (locatedFirstAfterPrefix source prefixTrace left (MoreTransitions right suffix) (originalDecomposition step))
        (replayActionOrigin (swappedOccurrenceCorrespondence step) late)
        (sym (adjacentSecondComesFromFirst (transitionCount prefixTrace)
          (replace {p = \n => AdjacentSwapOrdinalRelation (transitionCount prefixTrace) n
            (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence step) late))}
            lateAt (operationalOrdinalRelation (swappedOccurrenceFold step) late)))))
      Right rightSafe => rightSafe a (samePhysicalOrdinalAction source
        (locatedSecondAfterPrefix source prefixTrace left right suffix (originalDecomposition step))
        (replayActionOrigin (swappedOccurrenceCorrespondence step) early)
        (trans (transitionPrefixLength prefixTrace left) (sym (adjacentFirstComesFromSecond (transitionCount prefixTrace)
          (replace {p = \n => AdjacentSwapOrdinalRelation (transitionCount prefixTrace) n
            (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence step) early))}
            earlyAt (operationalOrdinalRelation (swappedOccurrenceFold step) early))))))

||| Restricted, source-local witnesses for an actual path, not a hypothesis
||| of Theorem 73. A general producer need only avoid *selected* pairs;
||| this easier-to-check class excludes all Remove/Remove crossings.
public export
data RemovalOrderReplay :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {target : Transitions first targetLast} ->
  FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target -> Type where
  RemovalReplayEnd :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {start, end : SystemState name key value world error} -> {trace : Transitions start end} ->
    RemovalOrderReplay (the (FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq trace trace) FiniteAdjacentSwapDone)
  RemovalReplayStep :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {first, lo, mid, hi, sourceLast, targetLast : SystemState name key value world error} ->
    {original : Transitions first sourceLast} ->
    {prior : Transitions first lo} -> {left : Transition lo mid} -> {right : Transition mid hi} ->
    {later : Transitions hi sourceLast} -> {orientation : AdjacentSwapOrientationEvidence left right} ->
    {diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right} ->
    {next : AdjacentSwapResult name key world error value protocol nameEq keyEq original prior left right later diamond} ->
    {target : Transitions first targetLast} ->
    {rest : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (swappedTrace next) target} ->
    Either ((child : name) -> Not (transitionAction left = ORemove child)) ((child : name) -> Not (transitionAction right = ORemove child)) ->
    RemovalOrderReplay rest -> RemovalOrderReplay (FiniteAdjacentSwapStep original prior left right later orientation diamond next target rest)

export
0 removalOrderAcrossReplay :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {target : Transitions first targetLast} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) -> RemovalOrderReplay chain ->
  {a, b : name} -> (early : LocatedActionOccurrence (ORemove a) target) -> (late : LocatedActionOccurrence (ORemove b) target) ->
  LT (locatedActionOrdinal early) (locatedActionOrdinal late) ->
  LT (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) early))
     (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) late))
removalOrderAcrossReplay FiniteAdjacentSwapDone RemovalReplayEnd early late ordered = ordered
removalOrderAcrossReplay (FiniteAdjacentSwapStep source prior left right later orientation diamond result target tail)
  (RemovalReplayStep choice supportedTail) early late ordered =
    nativeSwapPreservesRemoveOrder source prior left right later diamond result choice
      (replayActionOrigin (finiteDerivationOccurrenceCorrespondence tail) early)
      (replayActionOrigin (finiteDerivationOccurrenceCorrespondence tail) late)
      (removalOrderAcrossReplay tail supportedTail early late ordered)

||| Inspect each reached source pair (not the initial action list). The result
||| records genuine admissibility where it succeeds; Nothing is not an
||| impossibility proof for the weaker selected-anchor-only strategy.
export
0 inspectRemovalOrderReplay :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {target : Transitions first targetLast} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) -> Maybe (RemovalOrderReplay chain)
inspectRemovalOrderReplay FiniteAdjacentSwapDone = Just RemovalReplayEnd
inspectRemovalOrderReplay {name} {key} {world} {error} {value}
  (FiniteAdjacentSwapStep source prior left right later orientation diamond result target tail) =
    case inspectRemovalOrderReplay tail of
      Nothing => Nothing
      Just suffix => case check (transitionAction left) of
        Just allowed => Just (RemovalReplayStep (Left allowed) suffix)
        Nothing => case check (transitionAction right) of
          Just allowed => Just (RemovalReplayStep (Right allowed) suffix)
          Nothing => Nothing
  where
    0 check : (action : Action name key value world error) -> Maybe ((child : name) -> Not (action = ORemove child))
    check (OInsert _ _ _) = Just (\child, exact => case exact of Refl impossible)
    check (ORetire _) = Just (\child, exact => case exact of Refl impossible)
    check (ORemove _) = Nothing
    check (LBegin _) = Just (\child, exact => case exact of Refl impossible)
    check (LAdvance _) = Just (\child, exact => case exact of Refl impossible)
    check (LDivert _) = Just (\child, exact => case exact of Refl impossible)
    check (LLeave _) = Just (\child, exact => case exact of Refl impossible)
    check (LUnload _) = Just (\child, exact => case exact of Refl impossible)
