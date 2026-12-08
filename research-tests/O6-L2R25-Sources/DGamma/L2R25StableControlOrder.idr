module DGamma.L2R25StableControlOrder

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R18NativePassage
import DGamma.L2R23ChainWord
import DGamma.L2R25StableSchedule
import DGamma.L2R25StableMotion
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

public export
retireLabel : {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> Maybe name
retireLabel (ORetire child) = Just child
retireLabel _ = Nothing
