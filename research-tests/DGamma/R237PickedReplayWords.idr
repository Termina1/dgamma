module DGamma.R237PickedReplayWords

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.CP5O19SurfaceSpike
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R213TwoProvisionSanction
import DGamma.R214bPairClosed
import DGamma.R220BATrajectory
import DGamma.R221BABlockShape
import DGamma.R221BABlockFirst
import DGamma.R221BABlockSecond
import DGamma.R222MacroOccurrence
import DGamma.R222SerialCheckedReplay
import DGamma.R231Cut16Body
import DGamma.R231Cut16Sanction
import DGamma.R232ForcedTailExtension
import DGamma.R234OriginalDisposal
import DGamma.R236NativeTape
import DGamma.R236ReselectionGeometry
import DGamma.R236ReselectedSafety
import DGamma.R236PickedMacroGeometry
import DGamma.R237SegmentedReplay
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| For one actor, a literal dependent body equality suffices for equality
||| of complete words. This does not identify any Begin or grammar proofs.
export
0 r237CompleteBlockWordCong : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {a, z : SystemState name key value world error} -> {run : Transitions a z} ->
  (one, other : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner run) ->
  (the (start : SystemState name key value world error ** end : SystemState name key value world error ** Transitions start end)
    (blockStart one ** blockEnd one ** blockBody one) = (blockStart other ** blockEnd other ** blockBody other)) ->
  macroNativeWord (r237CompleteBlock one) = macroNativeWord (r237CompleteBlock other)
r237CompleteBlockWordCong {owner} one other sameBody =
  cong (LBegin owner ::) (cong (\slice => macroNativeWord (DPair.snd (DPair.snd slice))) sameBody)

||| Read the right word at two actual same-run cuts. Width and opening
||| count locate the tape; they do not identify the two block witnesses.
export
0 r237PickedRightThroughFull : {n, k, w, e : Type} -> {v : k -> Type} ->
  {ne : DecEq n} -> {ke : DecEq k} -> {owner : n} ->
  {first, end : SystemState n k v w e} -> {run : Transitions first end} ->
  (grown, full : LocatedOpenEpisodeBlock n k w e v ne ke owner run) ->
  transitionCount (traceBeforeBlock grown) = transitionCount (traceBeforeBlock full) ->
  actorBlockTransitionCount grown = actorBlockTransitionCount full ->
  macroNativeWord (r237CompleteBlock grown) = macroNativeWord (r237CompleteBlock full)
r237PickedRightThroughFull {n} {k} {w} {e} {v} {ne} {ke} {owner} {run} grown full cuts widths = r237CompleteBlockWordCong grown full
  (r236SameNativeSlice run (prefixToBlockOpening grown) (blockBody grown) (traceAfterBlock grown)
    (r236LocatedNativeSplit grown) (prefixToBlockOpening full) (blockBody full) (traceAfterBlock full)
    (r236LocatedNativeSplit full)
    (trans (openingCount grown) (trans (cong S cuts) (sym (openingCount full))))
    (successorEqualityInjective widths))
  where
    0 openingCount : (block : LocatedOpenEpisodeBlock n k w e v ne ke owner run) ->
      transitionCount (prefixToBlockOpening block) = S (transitionCount (traceBeforeBlock block))
    openingCount block = trans (r236NativeAppendCount (traceBeforeBlock block)
        (MoreTransitions (beginTransition (blockOpening block)) NoTransitions))
      (trans (sym (plusSuccRightSucc (transitionCount (traceBeforeBlock block)) 0))
        (cong S (plusZeroRightNeutral (transitionCount (traceBeforeBlock block)))))

||| The first BA reference window licenses the complete renamed original
||| right word, including its final Retire and Remove.
export
0 r237OldRightLocalWord :
  macroNativeWord (r237CompleteBlock r221BABlock0) =
  map (macroRenameAction (renameForward r220NameSwap)) (macroNativeWord (r237CompleteBlock r213PairRightBlock))
r237OldRightLocalWord = Refl

||| The second BA reference window consumes the complete renamed original
||| left word, independently of the first window's successful check.
export
0 r237OldLeftLocalWord :
  macroNativeWord (r237CompleteBlock r221BABlock4) =
  map (macroRenameAction (renameForward r220NameSwap)) (macroNativeWord (r237CompleteBlock r213PairLeftBlock))
r237OldLeftLocalWord = Refl

||| The three local reference words are the requests of the reselected
||| source members. The terminal request is empty by the selected remainder,
||| not by replacing the grown block with a historical nomination.
export
0 r237PickedBAWords : (picked : R236Clip16Pick) ->
  (macroNativeWord (r237CompleteBlock r221BABlock0) = map (macroRenameAction (renameForward r220NameSwap))
    (macroNativeWord (r237CompleteBlock (decomposedBlock (reselected picked) 0 (There Here)))),
   macroNativeWord (r237CompleteBlock r221BABlock4) = map (macroRenameAction (renameForward r220NameSwap))
    (macroNativeWord (r237CompleteBlock (decomposedBlock (reselected picked) 4 Here))),
   macroNativeWord (traceAfterBlock r221BABlock4) =
    macroNativeWord (traceAfterBlock (decomposedBlock (reselected picked) 0 (There Here))))
r237PickedBAWords picked =
  (trans r237OldRightLocalWord (cong (map (macroRenameAction (renameForward r220NameSwap))) (sym sameRight)),
   trans r237OldLeftLocalWord (cong (map (macroRenameAction (renameForward r220NameSwap)))
     (sym (r237CompleteBlockWordCong (decomposedBlock (reselected picked) 4 Here)
       r213PairLeftBlock (Builtin.snd (r236DisposalLeftGeometry picked))))),
   trans (emptyWord (traceAfterBlock r221BABlock4) Refl)
     (sym (emptyWord (traceAfterBlock (decomposedBlock (reselected picked) 0 (There Here)))
       (Builtin.snd (Builtin.snd (Builtin.snd (r236PickedBands picked)))))))
  where
    0 emptyWord : {n, k, w, e : Type} -> {v : k -> Type} ->
      {a, z : SystemState n k v w e} -> (native : Transitions a z) ->
      transitionCount native = 0 -> macroNativeWord native = []
    emptyWord NoTransitions _ = Refl
    emptyWord (MoreTransitions _ _) lengthZero = case lengthZero of Refl impossible

    0 readRight : {first, end : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
      {run : Transitions first end} ->
      (grown, full : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue
        (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 run) ->
      (transitionCount (traceBeforeBlock grown) = 10, actorBlockTransitionCount grown = 8) ->
      (transitionCount (traceBeforeBlock full) = 10, actorBlockTransitionCount full = 8) ->
      macroNativeWord (r237CompleteBlock grown) = macroNativeWord (r237CompleteBlock full)
    readRight grown full (cut, width) (oldCut, oldWidth) =
      r237PickedRightThroughFull grown full (trans cut (sym oldCut)) (trans width (sym oldWidth))

    0 sameRight : macroNativeWord (r237CompleteBlock (decomposedBlock (reselected picked) 0 (There Here))) =
      macroNativeWord (r237CompleteBlock r213PairRightBlock)
    sameRight = readRight (decomposedBlock (reselected picked) 0 (There Here)) r213PairRightBlock
      (Builtin.fst (Builtin.snd (Builtin.snd (r236PickedBands picked)))) (Refl, Refl)
