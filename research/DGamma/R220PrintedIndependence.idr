module DGamma.R220PrintedIndependence

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5PrintedDef60
import DGamma.CP5PrintedSimeq
import DGamma.Effects
import DGamma.Metatheory
import DGamma.R213LocalRowMaps
import DGamma.R220PrintedIterator
import DGamma.Section3Example
import DGamma.Unified
import Decidable.Equality

%default total
%unbound_implicits off

public export
exactEquality : {a : Type} -> Equivalence a
exactEquality = MkEquivalence Equal (\_ => Refl) (\eq => sym eq) (\p, q => trans p q)

public export
pairPrintedSimeq : Equivalence PairPrintedState
pairPrintedSimeq = printedStateEquivalence pairPrintedNameEq pairPrintedKeyEq (\_ => exactEquality)

||| A map may change ambient, but the row endomorphism has no ambient or
||| other-row inputs, and all registry control fields are kept literally.
record PrintedRow (actor : Nat) (runtime : PartialMap PairPrintedState) where
  constructor MkPrintedRow
  changeRow : PairRows -> PairRows
  0 printedRowResult : (origin : PairPrintedState) ->
    (out : PairPrintedState **
      (runtime origin = Just out,
       printedRegistry out = printedRegistry origin,
       pairOwn actor out = changeRow (pairOwn actor origin),
       (other : Nat) -> Not (other = actor) -> pairOwn other out = pairOwn other origin))

0 printedRowWrite : (actor : Nat) -> (ambient : ToyRuntime -> ToyRuntime) ->
  (rows : PairRows -> PairRows) -> PrintedRow actor (Just . pairWrite actor ambient rows)
printedRowWrite actor ambient rows = MkPrintedRow rows runs
  where
    0 runs : (origin : PairPrintedState) ->
      (out : PairPrintedState **
        (Just (pairWrite actor ambient rows origin) = Just out,
         printedRegistry out = printedRegistry origin,
         pairOwn actor out = rows (pairOwn actor origin),
         (other : Nat) -> Not (other = actor) -> pairOwn other out = pairOwn other origin))
    runs (MkPrintedState fibers runtime) =
      case rowResult (totalRowWrite pairPrintedNameEq actor rows)
        (setEffectAmbient (ambient (effectAmbient runtime)) runtime) of
          (observed ** (equation, _, own, others)) =>
            (MkPrintedState fibers observed **
              (cong (map (MkPrintedState fibers)) equation, Refl, own, others))

0 printedRowCompose : {actor : Nat} -> {after, before : PartialMap PairPrintedState} ->
  PrintedRow actor after -> PrintedRow actor before -> PrintedRow actor (partialCompose after before)
printedRowCompose afterRow beforeRow = MkPrintedRow (changeRow afterRow . changeRow beforeRow) (\origin =>
  case printedRowResult beforeRow origin of
    (middle ** (beforeRuns, middleRegistry, middleRow, middleForeign)) =>
      case printedRowResult afterRow middle of
        (output ** (afterRuns, outputRegistry, outputRow, outputForeign)) =>
          (output ** (rewrite beforeRuns in afterRuns,
            trans outputRegistry middleRegistry,
            trans outputRow (cong (changeRow afterRow) middleRow),
            \other, distinct => trans (outputForeign other distinct) (middleForeign other distinct))))

0 forwardsRow : (actor : Nat) -> (stage : PairStage) ->
  PrintedRow actor (Just . stageForward stage actor)
forwardsRow actor ParentIter = printedRowWrite actor id (const emptyContext)
forwardsRow actor InstallIter = printedRowWrite actor toggleProvider (const (DGamma.CalculusChecks.contextA True))
forwardsRow actor FinishIter = printedRowWrite actor id providerRows

0 inverseRow : (actor : Nat) -> (stage : PairStage) -> (origin : PairPrintedState) ->
  PrintedRow actor (Just . stageUndo stage actor origin)
inverseRow actor ParentIter origin = printedRowWrite actor id (const emptyContext)
inverseRow actor InstallIter origin = printedRowWrite actor toggleProvider (const (providerRows (pairOwn actor origin)))
inverseRow actor FinishIter origin = printedRowWrite actor id providerRows

0 pairMonoidRows : (actor : Nat) -> {0 seed : PairStage} ->
  (word : PrintedMonoid (pairSplitStep actor) seed) -> PrintedRow actor (runPrintedMonoid word)
pairMonoidRows actor PrintedIdentity = MkPrintedRow id (\origin =>
  (origin ** (Refl, Refl, Refl, \_, _ => Refl)))
pairMonoidRows actor (PrintedForward current _) = forwardsRow actor current
pairMonoidRows actor (PrintedInverse current _ origin) = inverseRow actor current origin
pairMonoidRows actor (PrintedCompose after before) =
  printedRowCompose (pairMonoidRows actor after) (pairMonoidRows actor before)

0 sameRegistryRows : (left, right : PairPrintedState) ->
  printedRegistry left = printedRegistry right ->
  ((n : Nat) -> pairOwn n left = pairOwn n right) -> relation pairPrintedSimeq left right
sameRegistryRows (MkPrintedState fibers left) (MkPrintedState other right) same rows =
  replace {p = \registry => relation pairPrintedSimeq (MkPrintedState fibers left) (MkPrintedState registry right)}
    same (printedSimeqFromRows pairPrintedNameEq pairPrintedKeyEq (\_ => exactEquality)
      fibers left right (\n => cong bindings (rows n)))

0 pairRowsCommute : (left, right : Nat) -> Not (left = right) ->
  {leftMap, rightMap : PartialMap PairPrintedState} ->
  PrintedRow left leftMap -> PrintedRow right rightMap ->
  PartialCommute pairPrintedSimeq leftMap rightMap
pairRowsCommute left right distinct leftOwned rightOwned origin =
  case printedRowResult leftOwned origin of
    (leftState ** (leftRuns, leftRegistry, leftRow, leftOther)) =>
      case printedRowResult rightOwned origin of
        (rightState ** (rightRuns, rightRegistry, rightRow, rightOther)) =>
          case printedRowResult leftOwned rightState of
            (lr ** (lrRuns, lrRegistry, lrRow, lrOther)) =>
              case printedRowResult rightOwned leftState of
                (rl ** (rlRuns, rlRegistry, rlRow, rlOther)) =>
                  rewrite rightRuns in rewrite leftRuns in rewrite lrRuns in rewrite rlRuns in
                    PartialDefined (sameRegistryRows lr rl
                      (trans (trans lrRegistry rightRegistry) (sym (trans rlRegistry leftRegistry)))
                      (\candidate => case decEq @{pairPrintedNameEq} candidate left of
                        Yes Refl => trans lrRow (trans (cong (changeRow leftOwned) (rightOther left distinct))
                          (sym (trans (rlOther left distinct) leftRow)))
                        No offLeft => case decEq @{pairPrintedNameEq} candidate right of
                          Yes Refl => trans (trans (lrOther right offLeft) rightRow)
                            (sym (trans rlRow (cong (changeRow rightOwned) (leftOther right offLeft))))
                          No offRight => trans (trans (lrOther candidate offLeft) (rightOther candidate offRight))
                            (sym (trans (rlOther candidate offRight) (leftOther candidate offLeft)))))

0 sameUndo : (stage : PairStage) -> (actor : Nat) -> (moved, origin, probe : PairPrintedState) ->
  pairOwn actor moved = pairOwn actor origin ->
  stageUndo stage actor moved probe = stageUndo stage actor origin probe
sameUndo ParentIter actor moved origin probe same = Refl
sameUndo InstallIter actor moved origin probe same =
  cong (\row => pairWrite actor toggleProvider (const (providerRows row)) probe) same
sameUndo FinishIter actor moved origin probe same = Refl

0 pairRowYieldStable : (left, right : Nat) -> Not (left = right) ->
  (current : PairStage) -> {foreign : PartialMap PairPrintedState} ->
  PrintedRow right foreign -> (origin : PairPrintedState) ->
  PrintedStable pairPrintedSimeq exactEquality (pairSplitStep left) current foreign origin
pairRowYieldStable left right distinct current row origin =
  case printedRowResult row origin of
    (moved ** (exact, _, _, keeps)) => rewrite exact in
      BothPrintedYields (\probe => rewrite sameUndo current left moved origin probe (keeps left distinct) in
          PartialDefined (reflexive pairPrintedSimeq _))
        (maybeRelatedRefl exactEquality (stageNext current)) Refl

||| The row argument does not assume the providers were run, or choose a
||| special registry or ambient at which to probe the split callbacks.
||| This family does not include the O-Insert/O-Retire maps of Def. 47.
export
0 pairSplitCallbackFamily : (installed : Nat -> PairStage -> Type) ->
  PrintedPairwise Nat PairPrintedState PairStage PairComponent
    pairPrintedSimeq exactEquality installed pairSplitStep
pairSplitCallbackFamily installed = MkPrintedPairwise
  (\left, right, distinct, _, _, _, _, ls, rs =>
    pairRowsCommute left right distinct (pairMonoidRows left ls) (pairMonoidRows right rs))
  (\left, right, distinct, _, _, current, _, _, _, foreign, origin =>
    pairRowYieldStable left right distinct current (pairMonoidRows right foreign) origin)
