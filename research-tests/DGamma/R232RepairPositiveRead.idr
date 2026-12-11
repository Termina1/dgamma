module DGamma.R232RepairPositiveRead

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R213TwoProvisionSanction
import DGamma.R220BATrajectory
import DGamma.R221BABlockFirst
import DGamma.R221BABlockSecond
import DGamma.R221BABlockFields
import DGamma.R221PairReadLayout
import DGamma.R221BAInvariantFinal
import DGamma.R222MacroAdjacentLayout
import DGamma.R222MacroEndpoint
import DGamma.R222MacroOccurrence
import DGamma.R222R221NominalIntegration
import DGamma.R223ReturnedReplay
import DGamma.R231Cut16Body
import DGamma.R231Cut16Sanction
import DGamma.R232ForcedTailExtension
import DGamma.R232RepairedCut
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exercise the real R220/R221 full-right position law at the new
||| selector. Read both reached scalar facts from the old native BA window;
||| no conversion or equality of dependent block witnesses is used.
public export
0 repairedLayout :
  (actorBlockTransitionCount repairedRightBlock = actorBlockTransitionCount r221BABlock0,
   (offset : Nat) -> LT offset (actorBlockTransitionCount repairedRightBlock) ->
     renameForward r220PositionSwap (transitionCount (traceBeforeBlock repairedRightBlock) + offset) =
       transitionCount (traceBeforeBlock r221BABlock0) + offset)
repairedLayout =
  adapt repairedRightBlock r221BABlock0
    (Builtin.fst (Builtin.snd (Builtin.snd (Builtin.snd repairedRightNativeRead)))) (Builtin.fst (Builtin.snd (Builtin.snd (Builtin.snd (Builtin.snd repairedRightNativeRead)))))
    (Builtin.fst r221BABlockPositions) (cong S (Builtin.fst (Builtin.snd r221BABlockPositions)))
  where
    0 adapt : {sourceEnd, reachedEnd : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
      {source : Transitions (r213PairCut 0) sourceEnd} -> {reached : Transitions (r213PairCut 0) reachedEnd} ->
      (ab : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 source) ->
      (ba : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 reached) ->
      transitionCount (traceBeforeBlock ab) = 10 -> actorBlockTransitionCount ab = 8 ->
      transitionCount (traceBeforeBlock ba) = 2 -> actorBlockTransitionCount ba = 8 ->
      (actorBlockTransitionCount ab = actorBlockTransitionCount ba,
       (offset : Nat) -> LT offset (actorBlockTransitionCount ab) ->
         renameForward r220PositionSwap (transitionCount (traceBeforeBlock ab) + offset) =
           transitionCount (traceBeforeBlock ba) + offset)
    adapt ab ba abStart abWidth baStart baWidth = (trans abWidth (sym baWidth),
      \offset, fit => trans (cong (\start => renameForward r220PositionSwap (start + offset)) abStart)
        (trans (Builtin.snd (Builtin.fst r220PositionLaw offset (replace {p = LT offset} abWidth fit)))
               (cong (+ offset) (sym baStart))))

||| Read the right interval *backwards* at the same width, at its exact
||| newly selected AB member. The scalar inverse here is not a trace cast.
export
0 repairedReachedRead :
  (offset : Nat) -> LT offset (actorBlockTransitionCount r221BABlock0) ->
  renameBackward r220PositionSwap (transitionCount (traceBeforeBlock r221BABlock0) + offset) =
  transitionCount (traceBeforeBlock (decomposedBlock repairedCutDecomposition 0 (There Here))) + offset
repairedReachedRead = invert r220PositionSwap (transitionCount (traceBeforeBlock repairedRightBlock))
  (transitionCount (traceBeforeBlock r221BABlock0)) (actorBlockTransitionCount repairedRightBlock)
  (actorBlockTransitionCount r221BABlock0) repairedLayout
  where
    0 invert : (permutation : NameBijection Nat) -> (source, target, oldWidth, newWidth : Nat) ->
      (oldWidth = newWidth,
       (offset : Nat) -> LT offset oldWidth -> renameForward permutation (source + offset) = target + offset) ->
      (offset : Nat) -> LT offset newWidth -> renameBackward permutation (target + offset) = source + offset
    invert permutation source target oldWidth newWidth (width, forward) offset fits =
      trans (cong (renameBackward permutation) (sym (forward offset (replace {p = LT offset} (sym width) fits))))
        (renameLeftInverse permutation (source + offset))
