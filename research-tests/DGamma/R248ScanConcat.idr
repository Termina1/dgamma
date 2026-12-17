module DGamma.R248ScanConcat

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionGenerationScan
import Decidable.Equality

%default total
%unbound_implicits off

||| The standard native scanner resumes at its own prefix ordinal and live
||| environment. Concatenation keeps both scalar observations exactly.
public export
0 r248ScanConcat :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (start : Nat) -> (live : GenerationEnvironment name) ->
  {initial, cut, end : SystemState name key value world error} ->
  (earlier : Transitions initial cut) -> (later : Transitions cut end) ->
  (scanFinalOrdinal (scanGenerations nameEq start live (appendTransitions earlier later)) =
    scanFinalOrdinal (scanGenerations nameEq (scanFinalOrdinal (scanGenerations nameEq start live earlier))
      (scanFinalLive (scanGenerations nameEq start live earlier)) later),
   scanFinalLive (scanGenerations nameEq start live (appendTransitions earlier later)) =
    scanFinalLive (scanGenerations nameEq (scanFinalOrdinal (scanGenerations nameEq start live earlier))
      (scanFinalLive (scanGenerations nameEq start live earlier)) later))
r248ScanConcat nameEq start live NoTransitions later = (Refl, Refl)
r248ScanConcat {name} {key} {world} {error} {value} {initial} nameEq start live (MoreTransitions {middle} (Fired stepNameEq stepKeyEq action tag eq) rest) later =
  case scanStep (appendTransitions rest later) of
    (wholeOrdinal, wholeLive) => case scanStep rest of
      (frontOrdinal, frontLive) =>
        rewrite wholeOrdinal in rewrite wholeLive in rewrite frontOrdinal in rewrite frontLive in
          r248ScanConcat nameEq (S start) (advanceGenerationEnvironment @{nameEq} start action live) rest later
  where
    0 scanStep : {last : SystemState name key value world error} -> (tail : Transitions middle last) ->
      (scanFinalOrdinal (scanGenerations nameEq start live (MoreTransitions (Fired {before = initial} {afterState = middle} stepNameEq stepKeyEq action tag eq) tail)) =
        scanFinalOrdinal (scanGenerations nameEq (S start) (advanceGenerationEnvironment @{nameEq} start action live) tail),
       scanFinalLive (scanGenerations nameEq start live (MoreTransitions (Fired {before = initial} {afterState = middle} stepNameEq stepKeyEq action tag eq) tail)) =
        scanFinalLive (scanGenerations nameEq (S start) (advanceGenerationEnvironment @{nameEq} start action live) tail))
    scanStep tail = observed (scanGenerations nameEq (S start) (advanceGenerationEnvironment @{nameEq} start action live) tail) Refl
      where
        0 observed : (result : GenerationScanResult name key world error value nameEq
          (S start) (advanceGenerationEnvironment @{nameEq} start action live) tail) ->
          scanGenerations nameEq (S start) (advanceGenerationEnvironment @{nameEq} start action live) tail = result ->
          (scanFinalOrdinal (scanGenerations nameEq start live (MoreTransitions (Fired {before = initial} {afterState = middle} stepNameEq stepKeyEq action tag eq) tail)) = scanFinalOrdinal result,
           scanFinalLive (scanGenerations nameEq start live (MoreTransitions (Fired {before = initial} {afterState = middle} stepNameEq stepKeyEq action tag eq) tail)) = scanFinalLive result)
        observed (MkGenerationScanResult _ _ _) exact = rewrite exact in (Refl, Refl)
