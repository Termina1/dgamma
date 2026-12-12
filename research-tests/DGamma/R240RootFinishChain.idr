module DGamma.R240RootFinishChain

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R230SerialRootBegin
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R240RootActivationPair
import DGamma.R240OriginalRootBegin
import DGamma.R240SealedHead
import DGamma.R240FinishAtReturnedCut
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The authentic second node retains the opaque reached result, not just
||| its projection to a tape with a matching action word.
public export
record R240FinishSwap
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, first, middle, last, final : SystemState name key value world error}
  (current : Transitions initial final) (front : Transitions initial first)
  (left : Transition first middle) (right : Transition middle last) (remaining : Transitions last final) where
  constructor MkR240FinishSwap
  finishDiamond : LocalRelationalDiamond name key world error value nameEq keyEq left right
  finishResult : AdjacentSwapResult name key world error value protocol nameEq keyEq current front left right remaining finishDiamond
  finishLocalStep : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq current (swappedTrace finishResult)
