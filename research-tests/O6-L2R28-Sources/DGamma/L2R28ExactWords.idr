module DGamma.L2R28ExactWords

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.L2R16AnchorStates
import DGamma.L2R19IndexedCore
import DGamma.L2R23CandidateWord
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R27Native
import DGamma.L2R27Source
import DGamma.L2R27Candidate
import DGamma.L2R28MoveInventory
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

public export
registeredLabels : List (Action Nat Bool (\key => Unit) Unit String)
registeredLabels = [registeredAction 0, registeredAction 1, registeredAction 2, registeredAction 3,
  registeredAction 4, registeredAction 5, registeredAction 6, registeredAction 7, registeredAction 8,
  registeredAction 9, registeredAction 10, registeredAction 11]

export
0 registeredLabelsExact : nativeActionWord registeredTrail = registeredLabels
registeredLabelsExact = Refl
