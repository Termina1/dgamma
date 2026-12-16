module DGamma.L2R107NormalizeAtTerminal

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R106NormalizeRestricted
import DGamma.L2R106RestrictedNormalization
import DGamma.L2R106UnslottedInput
import DGamma.L2R107AgreesWithNormalization
import DGamma.L2R107SelectedPath
import DGamma.L2R107SelectedStep
import DGamma.L2R107SelectedTerminal

%default total
%unbound_implicits off

||| On a relationally terminal input, R106 returns that very unslotted
||| input and counts zero successful moves. It may still try a request.
export
0 normalizeAtTerminal : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (source : UnslottedInput initialName initialKey initial) -> (0 stopped : SelectedTerminal ne ke source) ->
  (DPair.fst (normalizeRestricted ne ke source) = source,
    DPair.fst (DPair.snd (normalizeRestricted ne ke source)) = Z)
normalizeAtTerminal ne ke source stopped = case agreesWithNormalization ne ke source PathDone stopped of
  (sameEnd, sameCount) => (sym sameEnd, sym sameCount)
