module DGamma.L2R53PrefixTotal

import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R53TotalChecker

%default total
%unbound_implicits off

||| The literal ten-edge common prefix includes both real Parent iterators
||| and its Finish. The check reads each actual actor, not all fibers at cuts.
public export
0 publishingPrefixTotal : TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries) siblingPrefix
publishingPrefixTotal = traceActorTablesSound (fst fixtureDictionaries) (snd fixtureDictionaries) siblingPrefix Refl
