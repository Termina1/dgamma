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
