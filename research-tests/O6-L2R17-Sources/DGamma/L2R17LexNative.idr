module DGamma.L2R17LexNative

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Native evaluator and source snapshot trail built together. A rejection
||| ends the prefix; subsequent evidence must certify that all edges ran.
public export
runNativeAvailability : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (source : SystemState name key value world error) ->
  List (Action name key value world error) ->
  (finalState : SystemState name key value world error **
    (trace : Transitions source finalState **
      DGamma.CP3.AvailabilityTrace name key world error value trace))
runNativeAvailability nameEq keyEq source [] = (source ** (NoTransitions ** AvailabilityEnd source))
runNativeAvailability nameEq keyEq source (action :: rest) =
  case fire nameEq keyEq action source of
    Nothing => (source ** (NoTransitions ** AvailabilityEnd source))
    Just (MkTransitionResult middle tag step) =>
      case runNativeAvailability nameEq keyEq middle rest of
        (end ** (tail ** trail)) =>
          (end ** (MoreTransitions step tail ** AvailabilityStep source step tail trail))
