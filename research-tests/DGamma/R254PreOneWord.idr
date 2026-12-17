module DGamma.R254PreOneWord

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19ReplayObservationSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R254FirstReturnLabelWord
import DGamma.R254TakeNativePrefix
import Data.List

%default total
%unbound_implicits off

||| The actual early cut ends two edges after the actual Root4 input.
||| The trailing Root2 labels are taken from the native first return's word.
public export
0 r254PreOneWord :
  {first, last : SystemState Nat R45Key R45Value Unit String} -> {tape : Transitions first last} ->
  (one : LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq 1 tape) ->
  transitionCount (traceBeforeBlock one) = 11 -> o19ActionWord tape = r254FirstReturnLabelWord ->
  o19ActionWord (traceBeforeBlock one) = take 8 r254FirstReturnLabelWord ++ [OInsert 4 Root r45Child, LBegin 2, LAdvance 2]
r254PreOneWord {tape} one count word = trans (sym (r254TakeNativePrefix (traceBeforeBlock one)
  (MoreTransitions (beginTransition (blockOpening one)) (appendTransitions (blockBody one) (traceAfterBlock one)))))
  (trans (cong (take (transitionCount (traceBeforeBlock one))) (cong o19ActionWord (blockDecomposition one)))
    (trans (cong (\n => take n (o19ActionWord tape)) count) (cong (take 11) word)))
