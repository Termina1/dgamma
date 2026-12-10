module DGamma.L2R35ObservedOpening

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5O19ResolvedOpeningRowSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R35AdmittedRoute
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Derive a genuine Child3 opening at the actual AB endpoint, retaining
||| the checker's OWN successor. This deliberately does not identify it with
||| any prescribed full proof-bearing state, including siblingLifeCut 1.
export
0 originalNeutralOpening : CheckedEarlyApplication Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) (siblingState 14) (LBegin 3) LBeginTag
originalNeutralOpening = o19BeginAtResolvedState (fst fixtureDictionaries) (snd fixtureDictionaries) 3
  (siblingState 14) (siblingProgram []) (ChildOf 0)
  (fiberTable (freshFiber (siblingProgram []) (ChildOf 0))) EmptyView Refl Refl
  (releaseCheckCut (fst fixtureDictionaries) (snd fixtureDictionaries) siblingOriginalRoute
    (checkedTransitionTargetValid (siblingEdge 9)))
