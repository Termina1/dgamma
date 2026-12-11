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
