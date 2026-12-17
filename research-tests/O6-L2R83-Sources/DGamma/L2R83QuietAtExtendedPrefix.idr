module DGamma.L2R83QuietAtExtendedPrefix

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R26WordBirth
import DGamma.L2R74QuietExtension
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts
import DGamma.L2R83CancelFixedNativePrefix
import DGamma.L2R83DropReleaseQuiet

%default total
%unbound_implicits off

||| Refocus a quiet region at a longer literal prefix of that same tape.
||| Its actual indexed split, not merely an equal word, fixes the tail.
export
0 quietAtExtendedPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, start, pivot, final : SystemState name key value world error} ->
  (past : Transitions first start) -> (lead : Transitions start pivot) -> (tail : Transitions pivot final) ->
  {whole : Transitions first final} -> (region : QuietExtension ne ke past whole) ->
  (0 split : appendTransitions (appendTransitions past lead) tail = whole) ->
  QuietExtension ne ke (appendTransitions past lead) whole
quietAtExtendedPrefix {ne} {ke} past lead tail region split =
  MkQuietExtension tail (nativeTrailOfChain tail) split (\seed => dropReleaseQuiet past lead
    (replace {p = \suffix => ReleaseQuietCuts ne ke seed past suffix} sameTail (quietForSeed region seed)))
  where
    0 sameTail : quietTail region = appendTransitions lead tail
    sameTail = cancelFixedNativePrefix past (quietTail region) (appendTransitions lead tail)
      (trans (quietSplit region) (trans (sym split) (appendTransitionsAssociative past lead tail)))
