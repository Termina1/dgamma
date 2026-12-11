module DGamma.R222SerialCheckedReplay

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R222MacroOccurrence
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

public export
macroNativeWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, end : SystemState name key value world error} -> Transitions first end ->
  List (Action name key value world error)
macroNativeWord NoTransitions = []
macroNativeWord (MoreTransitions (Fired _ _ action _ _) rest) = action :: macroNativeWord rest
