module DGamma.L2R41ReleaseTriple

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R28InternalSchedules
import DGamma.L2R29LinkedSiblingRun
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30ThreeReleased
import DGamma.L2R41ReleaseScript
import DGamma.L2R41ReleaseInterpreter
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The complete R30 readiness roster before any of the three removals.
||| The third sibling here is the raw retired one, not surviving R38 Child3.
export
0 originalTripleRoster : LeafRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
  (fst fixtureDictionaries) 0 (registry (tripleCut 2)) [1,2,3]
originalTripleRoster = LeafRosterMore tripleAReady distinct tripleOtherLeaves
  where
    0 distinct : Not (Elem (the Nat 1) [2,3])
    distinct Here impossible
    distinct (There Here) impossible
    distinct (There (There later)) = absurd later
