module DGamma.L2R29TwoCuts

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R19IndexedCore
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R27Native
import DGamma.L2R27Source
import DGamma.L2R28ExactWords
import DGamma.L2R29Rise
import DGamma.L2R29PhysicalWord
import Data.Fin
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Constructor elimination on twelve bits. In particular no certificate
||| can continue past the final cons, where neither constructor fits [].
export
0 firstMaskRise : {slot : Nat} ->
  RiseAt slot [True, False, False, False, False, False, False, False, False, False, True, True] -> slot = 9
firstMaskRise (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseHere)))))))))) = Refl
firstMaskRise (RiseHere) impossible
firstMaskRise (RiseThere (RiseHere)) impossible
firstMaskRise (RiseThere (RiseThere (RiseHere))) impossible
firstMaskRise (RiseThere (RiseThere (RiseThere (RiseHere)))) impossible
firstMaskRise (RiseThere (RiseThere (RiseThere (RiseThere (RiseHere))))) impossible
firstMaskRise (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseHere)))))) impossible
firstMaskRise (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseHere))))))) impossible
firstMaskRise (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseHere)))))))) impossible
firstMaskRise (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseHere))))))))) impossible
firstMaskRise (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseHere))))))))))) impossible
firstMaskRise (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseHere)))))))))))) impossible
firstMaskRise (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseHere))))))))))))) impossible
firstMaskRise (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere _))))))))))))) impossible

||| On the post-first-swap mask there are exactly two possible positions.
export
0 secondMaskRise : {slot : Nat} ->
  RiseAt slot [True, False, False, False, False, False, False, False, False, True, False, True] -> Either (slot = 8) (slot = 10)
secondMaskRise (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseHere))))))))) = Left Refl
secondMaskRise (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseHere))))))))))) = Right Refl
secondMaskRise (RiseHere) impossible
secondMaskRise (RiseThere (RiseHere)) impossible
secondMaskRise (RiseThere (RiseThere (RiseHere))) impossible
secondMaskRise (RiseThere (RiseThere (RiseThere (RiseHere)))) impossible
secondMaskRise (RiseThere (RiseThere (RiseThere (RiseThere (RiseHere))))) impossible
secondMaskRise (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseHere)))))) impossible
secondMaskRise (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseHere))))))) impossible
secondMaskRise (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseHere)))))))) impossible
secondMaskRise (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseHere)))))))))) impossible
secondMaskRise (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseHere)))))))))))) impossible
secondMaskRise (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseHere))))))))))))) impossible
secondMaskRise (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere (RiseThere _))))))))))))) impossible

||| Positions of TWO consecutive real moves; no intermediate phase premise.
||| Only the binary words are classified, not the underlying native states.
export
0 registeredTwoMoveCuts : {middle, final : SystemState Nat Bool (\key => Unit) Unit String} ->
  {middleRun : Transitions (registeredState 0) middle} -> {endRun : Transitions (registeredState 0) final} ->
  {mid : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) middleRun} ->
  {endpoint : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) endRun} ->
  (first : AdmittedDistanceMove Nat Bool Unit String (\key => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail mid) ->
  (second : AdmittedDistanceMove Nat Bool Unit String (\key => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) mid endpoint) ->
  (length (prefixWord first) = 9,
   Either (length (prefixWord second) = 8) (length (prefixWord second) = 10))
registeredTwoMoveCuts {mid} first second = (firstAt, secondMaskRise
  (replace {p = RiseAt (length (prefixWord second))}
    (trans (cong (map isNativeRootBirth) middleExact) Refl) (admittedRise second)))
  where
    0 firstAt : length (prefixWord first) = 9
    firstAt = firstMaskRise (replace {p = RiseAt (length (prefixWord first))}
      (trans (cong (map isNativeRootBirth) registeredLabelsExact) Refl) (admittedRise first))
    0 middleExact : nativeActionWord mid = swapAdjacentAt 9 registeredLabels
    middleExact = trans (moveUpdatesPhysicalWord first 9 firstAt) (cong (swapAdjacentAt 9) registeredLabelsExact)
