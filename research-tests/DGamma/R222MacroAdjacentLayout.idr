module DGamma.R222MacroAdjacentLayout

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact cuts selected from BOTH real native decompositions. Endpoint traces
||| need not be equal: only the prefix is literally shared; later outside
||| transitions must retain their action/tag at the same physical ordinal.
public export
record MacroAdjacentLayout
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, sourceFinal, reachedFinal : SystemState name key value world error}
  {source : Transitions initial sourceFinal} {reached : Transitions initial reachedFinal}
  {left, right : name}
  (sourceLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left source)
  (sourceRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right source)
  (reachedRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right reached)
  (reachedLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left reached)
  (coordinates : NameBijection Nat) where
  constructor MkMacroAdjacentLayout
  sourceSelectedOrder : BlockBefore name key world error value nameEq keyEq
    source left right sourceLeft sourceRight
  reachedSelectedOrder : BlockBefore name key world error value nameEq keyEq
    reached right left reachedRight reachedLeft
  0 sourceNoGap : transitionCount (betweenBlocks sourceSelectedOrder) = 0
  0 reachedNoGap : transitionCount (betweenBlocks reachedSelectedOrder) = 0
  0 sharedNativePrefix :
    the (cut : SystemState name key value world error ** Transitions initial cut)
      (blockPreStart sourceLeft ** traceBeforeBlock sourceLeft) =
    (blockPreStart reachedRight ** traceBeforeBlock reachedRight)
  0 equalPrefixLength : transitionCount (traceBeforeBlock sourceLeft) =
    transitionCount (traceBeforeBlock reachedRight)
  0 leftInclusiveWidth : actorBlockTransitionCount sourceLeft =
    actorBlockTransitionCount reachedLeft
  0 rightInclusiveWidth : actorBlockTransitionCount sourceRight =
    actorBlockTransitionCount reachedRight
  0 equalSuffixLength : transitionCount (traceAfterBlock sourceRight) =
    transitionCount (traceAfterBlock reachedLeft)
  0 forwardPrefixFixed : (k : Nat) -> LT k (transitionCount (traceBeforeBlock sourceLeft)) ->
    renameForward coordinates k = k
  0 forwardSuffixFixed : (k : Nat) -> LTE
    (transitionCount (traceBeforeBlock sourceRight) + actorBlockTransitionCount sourceRight) k ->
    renameForward coordinates k = k
  0 backwardPrefixFixed : (k : Nat) -> LT k (transitionCount (traceBeforeBlock reachedRight)) ->
    renameBackward coordinates k = k
  0 backwardSuffixFixed : (k : Nat) -> LTE
    (transitionCount (traceBeforeBlock reachedLeft) + actorBlockTransitionCount reachedLeft) k ->
    renameBackward coordinates k = k
  0 forwardLeftInterval : (k : Nat) -> LT k (actorBlockTransitionCount sourceLeft) ->
    renameForward coordinates (transitionCount (traceBeforeBlock sourceLeft) + k) =
      transitionCount (traceBeforeBlock reachedLeft) + k
  0 forwardRightInterval : (k : Nat) -> LT k (actorBlockTransitionCount sourceRight) ->
    renameForward coordinates (transitionCount (traceBeforeBlock sourceRight) + k) =
      transitionCount (traceBeforeBlock reachedRight) + k
  0 backwardLeftInterval : (k : Nat) -> LT k (actorBlockTransitionCount reachedLeft) ->
    renameBackward coordinates (transitionCount (traceBeforeBlock reachedLeft) + k) =
      transitionCount (traceBeforeBlock sourceLeft) + k
  0 backwardRightInterval : (k : Nat) -> LT k (actorBlockTransitionCount reachedRight) ->
    renameBackward coordinates (transitionCount (traceBeforeBlock reachedRight) + k) =
      transitionCount (traceBeforeBlock sourceRight) + k

||| Derive a cut equation from a native BlockBefore, not from its actor
||| labels or a caller's scalar start. The same theorem applies in BA order.
export
0 macroNativeAdjacentCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftActor, rightActor : name} ->
  {initial, finalState : SystemState name key value world error} -> {trace : Transitions initial finalState} ->
  (left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor trace) ->
  (right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor trace) ->
  (order : BlockBefore name key world error value nameEq keyEq trace leftActor rightActor left right) ->
  transitionCount (betweenBlocks order) = 0 ->
  transitionCount (traceBeforeBlock right) = transitionCount (traceBeforeBlock left) + actorBlockTransitionCount left
macroNativeAdjacentCut {name} {key} {world} {error} {value} left right order noGap =
  successorEqualityInjective
    (trans (sym (prefixOne (traceBeforeBlock right) (beginTransition (blockOpening right))))
    (trans (cong transitionCount (blocksOrderedInGlobal order))
    (trans (countAppend (appendTransitions (traceBeforeBlock left) (actorBlockTrace left))
      (appendTransitions (betweenBlocks order) (MoreTransitions (beginTransition (blockOpening right)) NoTransitions)))
    (trans (cong (transitionCount (appendTransitions (traceBeforeBlock left) (actorBlockTrace left)) +)
      (prefixOne (betweenBlocks order) (beginTransition (blockOpening right))))
    (trans (cong (\count => transitionCount (appendTransitions (traceBeforeBlock left) (actorBlockTrace left)) + S count) noGap)
    (trans (plusCommutative (transitionCount (appendTransitions (traceBeforeBlock left) (actorBlockTrace left))) 1)
      (cong S (countAppend (traceBeforeBlock left) (actorBlockTrace left)))))))))
  where
    0 countAppend : {a, b, c : SystemState name key value world error} ->
      (before : Transitions a b) -> (after : Transitions b c) ->
      transitionCount (appendTransitions before after) = transitionCount before + transitionCount after
    countAppend NoTransitions after = Refl
    countAppend (MoreTransitions step rest) after = cong S (countAppend rest after)

    0 prefixOne : {a, b, c : SystemState name key value world error} ->
      (before : Transitions a b) -> (openEdge : Transition b c) ->
      transitionCount (appendTransitions before (MoreTransitions openEdge NoTransitions)) = S (transitionCount before)
    prefixOne before openEdge = trans (countAppend before (MoreTransitions openEdge NoTransitions))
      (plusCommutative (transitionCount before) 1)

||| The backward translation on an actual reached interval follows from
||| the checked coordinate inverse and equality of the two native widths.
export
0 macroInvertNativeBlockOffset :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, sourceFinal, reachedFinal : SystemState name key value world error} ->
  {source : Transitions first sourceFinal} -> {reached : Transitions first reachedFinal} ->
  (before : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor source) ->
  (after : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor reached) ->
  (coords : NameBijection Nat) ->
  (sameWidth : actorBlockTransitionCount before = actorBlockTransitionCount after) ->
  ((offset : Nat) -> LT offset (actorBlockTransitionCount before) ->
    renameForward coords (transitionCount (traceBeforeBlock before) + offset) =
      transitionCount (traceBeforeBlock after) + offset) ->
  (offset : Nat) -> LT offset (actorBlockTransitionCount after) ->
  renameBackward coords (transitionCount (traceBeforeBlock after) + offset) =
    transitionCount (traceBeforeBlock before) + offset
macroInvertNativeBlockOffset before after coords sameWidth forward offset fits =
  trans (cong (renameBackward coords) (sym (forward offset (replace {p = LT offset} (sym sameWidth) fits))))
    (renameLeftInverse coords (transitionCount (traceBeforeBlock before) + offset))

||| The actual ends of both swapped intervals agree. This derives the
||| outside suffix boundary from both real native positions and widths.
export
0 macroNativeFarCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftActor, rightActor : name} ->
  {first, sourceFinal, reachedFinal : SystemState name key value world error} ->
  {source : Transitions first sourceFinal} -> {reached : Transitions first reachedFinal} ->
  (abLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor source) ->
  (abRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor source) ->
  (baRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor reached) ->
  (baLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor reached) ->
  (ab : BlockBefore name key world error value nameEq keyEq source leftActor rightActor abLeft abRight) ->
  (ba : BlockBefore name key world error value nameEq keyEq reached rightActor leftActor baRight baLeft) ->
  transitionCount (betweenBlocks ab) = 0 -> transitionCount (betweenBlocks ba) = 0 ->
  transitionCount (traceBeforeBlock abLeft) = transitionCount (traceBeforeBlock baRight) ->
  actorBlockTransitionCount abLeft = actorBlockTransitionCount baLeft ->
  actorBlockTransitionCount abRight = actorBlockTransitionCount baRight ->
  transitionCount (traceBeforeBlock abRight) + actorBlockTransitionCount abRight =
    transitionCount (traceBeforeBlock baLeft) + actorBlockTransitionCount baLeft
macroNativeFarCut abLeft abRight baRight baLeft ab ba abGap baGap pre lSize rSize =
  trans (cong (+ actorBlockTransitionCount abRight) (macroNativeAdjacentCut abLeft abRight ab abGap))
    (trans (cong2 (+) (cong2 (+) pre lSize) rSize)
      (trans (swapOffsets (transitionCount (traceBeforeBlock baRight))
        (actorBlockTransitionCount baLeft) (actorBlockTransitionCount baRight))
        (cong (+ actorBlockTransitionCount baLeft) (sym (macroNativeAdjacentCut baRight baLeft ba baGap)))))
  where
    0 swapOffsets : (p, l, r : Nat) -> (p + l) + r = (p + r) + l
    swapOffsets p l r = trans (sym (plusAssociative p l r))
      (trans (cong (p +) (plusCommutative l r)) (plusAssociative p r l))

||| Build an actual two-window layout from both native decompositions,
||| common prefix, widths and the forward equations. All backward fields
||| are derived from inverse laws, not requested separately. This does not
||| construct a reached trace or assert that a composite is one interval swap.
export
0 macroBuildAdjacentLayout :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftActor, rightActor : name} ->
  {first, sourceFinal, reachedFinal : SystemState name key value world error} ->
  {source : Transitions first sourceFinal} -> {reached : Transitions first reachedFinal} ->
  (abLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor source) ->
  (abRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor source) ->
  (baRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor reached) ->
  (baLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor reached) ->
  (p : NameBijection Nat) ->
  (ab : BlockBefore name key world error value nameEq keyEq source leftActor rightActor abLeft abRight) ->
  (ba : BlockBefore name key world error value nameEq keyEq reached rightActor leftActor baRight baLeft) ->
  (abGap : transitionCount (betweenBlocks ab) = 0) -> (baGap : transitionCount (betweenBlocks ba) = 0) ->
  (shared : the (cut : SystemState name key value world error ** Transitions first cut)
      (blockPreStart abLeft ** traceBeforeBlock abLeft) = (blockPreStart baRight ** traceBeforeBlock baRight)) ->
  (lSize : actorBlockTransitionCount abLeft = actorBlockTransitionCount baLeft) ->
  (rSize : actorBlockTransitionCount abRight = actorBlockTransitionCount baRight) ->
  (suffix : transitionCount (traceAfterBlock abRight) = transitionCount (traceAfterBlock baLeft)) ->
  ((k : Nat) -> LT k (transitionCount (traceBeforeBlock abLeft)) -> renameForward p k = k) ->
  ((k : Nat) -> LTE (transitionCount (traceBeforeBlock abRight) + actorBlockTransitionCount abRight) k -> renameForward p k = k) ->
  ((k : Nat) -> LT k (actorBlockTransitionCount abLeft) ->
    renameForward p (transitionCount (traceBeforeBlock abLeft) + k) = transitionCount (traceBeforeBlock baLeft) + k) ->
  ((k : Nat) -> LT k (actorBlockTransitionCount abRight) ->
    renameForward p (transitionCount (traceBeforeBlock abRight) + k) = transitionCount (traceBeforeBlock baRight) + k) ->
  MacroAdjacentLayout name key world error value nameEq keyEq abLeft abRight baRight baLeft p
macroBuildAdjacentLayout abLeft abRight baRight baLeft p ab ba abGap baGap shared lSize rSize suffix pre post leftMove rightMove =
  MkMacroAdjacentLayout ab ba abGap baGap shared prefixLength lSize rSize suffix pre post
    (\k, fits => fixBackward k (pre k (replace {p = LT k} (sym prefixLength) fits)))
    (\k, fits => fixBackward k (post k (replace {p = \n => LTE n k} (sym farCut) fits)))
    leftMove rightMove
    (macroInvertNativeBlockOffset abLeft baLeft p lSize leftMove)
    (macroInvertNativeBlockOffset abRight baRight p rSize rightMove)
  where
    0 prefixLength : transitionCount (traceBeforeBlock abLeft) = transitionCount (traceBeforeBlock baRight)
    prefixLength = cong (\frame => transitionCount (snd frame)) shared

    0 farCut : transitionCount (traceBeforeBlock abRight) + actorBlockTransitionCount abRight =
      transitionCount (traceBeforeBlock baLeft) + actorBlockTransitionCount baLeft
    farCut = macroNativeFarCut abLeft abRight baRight baLeft ab ba abGap baGap prefixLength lSize rSize

    0 fixBackward : (k : Nat) -> renameForward p k = k -> renameBackward p k = k
    fixBackward k stays = trans (cong (renameBackward p) (sym stays)) (renameLeftInverse p k)
