module DGamma.L2R35HistoryBox

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Cache the three independent proofs without repeating the two complex
||| trace indices at each projection site. The trace tokens are erased.
public export
record RoutedHistoryBox {name, key, world, error : Type} {value : key -> Type}
  (protocol : RegistrationProtocol key value world error) (ne : DecEq name)
  {0 initial, aEnd, bEnd : SystemState name key value world error}
  (0 original : Transitions initial aEnd) (0 actual : Transitions initial bEnd) where
  constructor MkRoutedHistoryBox
  0 originalDiscipline : RegistrationDiscipline protocol ne original
  0 actualDiscipline : RegistrationDiscipline protocol ne actual
  0 actualGenerations : CanonicalRegistrationCorrespondence original actual []
