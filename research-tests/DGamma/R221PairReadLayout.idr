module DGamma.R221PairReadLayout

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R221PhysicalOccurrence
import DGamma.R213TwoProvisionBlocks
import DGamma.R221BABlockFirst
import DGamma.R221BABlockSecond
import DGamma.R221BABlockShape
import DGamma.R221BABlockFields
import DGamma.CP5RawClosingRankSpike
import DGamma.Core
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213ProvisionSource
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The scalar R220 position permutation respects the actual source blocks,
||| their contiguous reached BA destinations, and the complete off-band
||| prefix and suffix. Sizes here include the separate opening edge.
export
0 r221NativeBlockIntervalLayout :
  ((transitionCount (traceBeforeBlock r221BABlock0) = (transitionCount (traceBeforeBlock r213PairLeftBlock)),
    transitionCount (traceBeforeBlock r221BABlock4) = (transitionCount (traceBeforeBlock r213PairLeftBlock)) + (S (transitionCount (blockBody r213PairRightBlock))),
    S (transitionCount (blockBody r221BABlock0)) = (S (transitionCount (blockBody r213PairRightBlock))),
    S (transitionCount (blockBody r221BABlock4)) = (S (transitionCount (blockBody r213PairLeftBlock)))),
   (index : Nat) -> LT index (transitionCount (traceBeforeBlock r213PairLeftBlock)) -> renameForward r220PositionSwap index = index,
   (index : Nat) -> LTE ((transitionCount (traceBeforeBlock r213PairLeftBlock)) + ((S (transitionCount (blockBody r213PairLeftBlock))) + (S (transitionCount (blockBody r213PairRightBlock))))) index -> renameForward r220PositionSwap index = index,
   (offset : Nat) -> LT offset (S (transitionCount (blockBody r213PairLeftBlock))) ->
     renameForward r220PositionSwap ((transitionCount (traceBeforeBlock r213PairLeftBlock)) + offset) = (transitionCount (traceBeforeBlock r213PairLeftBlock)) + ((S (transitionCount (blockBody r213PairRightBlock))) + offset),
   (offset : Nat) -> LT offset (S (transitionCount (blockBody r213PairRightBlock))) ->
     renameForward r220PositionSwap ((transitionCount (traceBeforeBlock r213PairLeftBlock)) + ((S (transitionCount (blockBody r213PairLeftBlock))) + offset)) = (transitionCount (traceBeforeBlock r213PairLeftBlock)) + offset)
r221NativeBlockIntervalLayout = (alignDestinations r221BABlockPositions, beforeBand, afterBand, sourceLeft, sourceRight)
  where
    0 alignDestinations :
      ((transitionCount (traceBeforeBlock r221BABlock0)) = 2, (transitionCount (blockBody r221BABlock0)) = 7, (transitionCount (traceBeforeBlock r221BABlock4)) = 10, (transitionCount (blockBody r221BABlock4)) = 7) ->
      ((transitionCount (traceBeforeBlock r221BABlock0)) = (transitionCount (traceBeforeBlock r213PairLeftBlock)), (transitionCount (traceBeforeBlock r221BABlock4)) = (transitionCount (traceBeforeBlock r213PairLeftBlock)) + (S (transitionCount (blockBody r213PairRightBlock))),
       S (transitionCount (blockBody r221BABlock0)) = (S (transitionCount (blockBody r213PairRightBlock))), S (transitionCount (blockBody r221BABlock4)) = (S (transitionCount (blockBody r213PairLeftBlock))))
    alignDestinations (firstAt, firstWidth, secondAt, secondWidth) =
      (firstAt, secondAt, cong S firstWidth, cong S secondWidth)

    0 beforeBand : (index : Nat) -> LT index 2 -> renameForward r220PositionSwap index = index
    beforeBand Z _ = Refl
    beforeBand (S Z) _ = Refl
    beforeBand (S (S _)) (LTESucc (LTESucc LTEZero)) impossible

    0 offsetAbove : (lo, hi : Nat) -> LTE lo hi -> (extra : Nat ** hi = lo + extra)
    offsetAbove Z hi LTEZero = (hi ** Refl)
    offsetAbove (S lo) (S hi) (LTESucc earlier) = case offsetAbove lo hi earlier of
      (extra ** exact) => (extra ** cong S exact)

    0 afterBand : (index : Nat) -> LTE 18 index -> renameForward r220PositionSwap index = index
    afterBand index bound = case offsetAbove 18 index bound of
      (extra ** exact) => trans (cong (renameForward r220PositionSwap) exact) (trans (snd (snd r220PositionLaw) extra) (sym exact))

    0 sourceLeft : (offset : Nat) -> LT offset 8 ->
      renameForward r220PositionSwap (2 + offset) = 10 + offset
    sourceLeft offset fit = fst (fst r220PositionLaw offset fit)

    0 sourceRight : (offset : Nat) -> LT offset 8 ->
      renameForward r220PositionSwap (10 + offset) = 2 + offset
    sourceRight offset fit = snd (fst r220PositionLaw offset fit)
