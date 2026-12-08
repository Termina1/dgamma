module DGamma.L2R25StableMotion

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.L2R5Extensional
import DGamma.L2R5ExtensionalRetire
import DGamma.L2R6ForcedScan
import DGamma.L2R18NativePassage
import DGamma.L2R20RetireSquare
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23ChainWord
import DGamma.L2R23GroupPassage
import DGamma.L2R25StableSchedule
import DGamma.L2R25StableReplay
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Extend the common physical prefix of a crossing. Both splits are
||| transported by checked append associativity; suffix traces stay literal.
export
0 frameNativePassage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, first, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions first leftEnd} -> {right : Transitions first rightEnd} ->
  (pre : Transitions initial first) -> NativeRootPassage name key world error value left right ->
  NativeRootPassage name key world error value (appendTransitions pre left) (appendTransitions pre right)
frameNativePassage pre move = MkNativeRootPassage (passageRoot move) (passageComponent move) (passageCrossed move)
  (passageSource move) (passageOldMiddle move) (passageOldLocalEnd move) (passageNewMiddle move) (passageNewLocalEnd move)
  (appendTransitions pre (passagePrefix move)) (passageOldCross move) (passageOldRoot move)
  (passageNewRoot move) (passageNewCross move) (passageOldTail move) (passageNewTail move)
  (passageOldTailTrail move) (passageNewTailTrail move) (passageOldCrossAction move) (passageNewCrossAction move)
  (passageOldRootAction move) (passageNewRootAction move)
  (trans (appendTransitionsAssociative pre (passagePrefix move)
     (MoreTransitions (passageOldCross move) (MoreTransitions (passageOldRoot move) (passageOldTail move))))
    (cong (appendTransitions pre) (passageOldSplit move)))
  (trans (appendTransitionsAssociative pre (passagePrefix move)
     (MoreTransitions (passageNewRoot move) (MoreTransitions (passageNewCross move) (passageNewTail move))))
    (cong (appendTransitions pre) (passageNewSplit move))) (passageTailWord move)
