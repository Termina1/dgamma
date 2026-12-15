module DGamma.L2R63ObserverOpenSnapshots

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R14ActionShapes
import DGamma.L2R20DependentFixture
import DGamma.L2R21DependentProgram
import DGamma.L2R63NoRegistrationObserver
import DGamma.L2R63SingletonOpened
import DGamma.L2R63ObserverCut
import DGamma.L2R63ObserverBeginShape

%default total
%unbound_implicits off

||| Pair the actual cut snapshots. The early Begin and insertion-on-open
||| have the same ordered runtime data, not an assumed proof identity.
export
0 observerOpenSnapshots : (early : Bool) ->
  runtimeSnapshot (shapeTarget (observerBeginShape early)) = runtimeSnapshot (observerCut True early)
observerOpenSnapshots False = trans (shapeSnapshot (observerBeginShape False)) Refl
observerOpenSnapshots True = trans (shapeSnapshot (observerBeginShape True)) Refl
