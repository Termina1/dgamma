module DGamma.L2R27Candidate

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Iteration
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R23CandidateWord
import DGamma.L2R23SelectedPhase
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R27Source
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Projection of the checked source's actual elementary input labels,
||| with selected Root4/Remove2 inverted at slots 9 and 10.
public export
registeredAlternative : List (Action Nat Bool (\key => Unit) Unit String)
registeredAlternative = [registeredAction 0, registeredAction 1, registeredAction 2,
  registeredAction 3, registeredAction 4, registeredAction 5, registeredAction 6,
  registeredAction 7, registeredAction 8, registeredAction 10, registeredAction 9, registeredAction 11]
