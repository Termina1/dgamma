module DGamma.L2R107NormalizationIdempotent

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R106NormalizeRestricted
import DGamma.L2R106RestrictedNormalization
import DGamma.L2R106SlotFreeIteration
import DGamma.L2R106UnslottedInput
import DGamma.L2R107NormalizeAtTerminal
import DGamma.L2R107SelectedStep
import DGamma.L2R107SelectedTerminal
import DGamma.L2R107SlotFreeTerminal

%default total
%unbound_implicits off

||| Running R106 on its exact returned input, with unchanged decisions,
||| preserves that entire input and performs zero more successful moves.
||| No equality of the two normalization certificates is needed.
export
0 normalizationIdempotent : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (source : UnslottedInput initialName initialKey initial) ->
  (DPair.fst (normalizeRestricted ne ke (DPair.fst (normalizeRestricted ne ke source))) =
      DPair.fst (normalizeRestricted ne ke source),
    DPair.fst (DPair.snd (normalizeRestricted ne ke (DPair.fst (normalizeRestricted ne ke source)))) = Z)
normalizationIdempotent ne ke source = rerun (normalizeRestricted ne ke source)
  where
    0 rerun : (0 first : (reached : UnslottedInput initialName initialKey initial **
        (successes : Nat ** RestrictedNormalization ne ke source reached successes))) ->
      (DPair.fst (normalizeRestricted ne ke (DPair.fst first)) = DPair.fst first,
        DPair.fst (DPair.snd (normalizeRestricted ne ke (DPair.fst first))) = Z)
    rerun (reached ** (_ ** evidence)) = normalizeAtTerminal ne ke reached (slotFreeTerminal (retainedRun evidence))
