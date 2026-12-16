module DGamma.L2R47Original

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.Nat
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R35LeafSuffix
import DGamma.L2R33NativeCoverage
import DGamma.L2R39ReleaseCoverage
import DGamma.L2R39ParentStem
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R45Call
import DGamma.L2R45Survivor
import DGamma.L2R45Roots
import DGamma.L2R34Release
import DGamma.L2R35ObservedOpening
import DGamma.L2R35OriginalNeutralPair
import DGamma.L2R36SiblingCells
import DGamma.L2R37LeafValid
import DGamma.L2R37Root4
import DGamma.L2R38Root4Frame
import DGamma.L2R38Root5Stages
import DGamma.L2R38Root45Cells
import DGamma.L2R38SupportRoster
import DGamma.L2R41Root45Health

%default total
%unbound_implicits off

||| Read the checked Child3 Finish of the original AB constituent, whose
||| release cut is its own siblingState 14. No BA observation licenses it.
export
0 originalFinishedChildCells : SiblingFinishedCells (earlyApplicationFinal originalNeutralFinish)
originalFinishedChildCells = observeSiblingFinish (siblingState 14) (earlyApplicationFinal originalNeutralFinish)
  originalNeutralPair (\_ => Refl)

||| Check both lifecycle actions of the installed original-side Root4
||| at its own Child3 Finish, independently from the canonical branch.
public export
0 originalRoot4Life : (end : SystemState Nat Bool (\key => Unit) Unit String **
  EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4]
    (earlyApplicationFinal originalNeutralFinish) end)
originalRoot4Life = DGamma.L2R37Root4.startSupportedRoot4 (earlyApplicationFinal originalNeutralFinish) originalFinishedChildCells
  (singletonLeafValid (fst fixtureDictionaries) (snd fixtureDictionaries) originalNeutralPair)

||| The original Root4 Finish changes precisely its own cell and retains
||| the checked monitor used at the next original opening.
export
0 originalRoot4Frame : Root4Frame (earlyApplicationFinal originalNeutralFinish) (DPair.fst originalRoot4Life)
originalRoot4Frame = observeRoot4Life originalFinishedChildCells (DPair.snd originalRoot4Life)

||| Root5's original applicability uses the real post-Root4 frame.
public export
0 originalRoot5Life : (end : SystemState Nat Bool (\key => Unit) Unit String **
  EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5] (DPair.fst originalRoot4Life) end)
originalRoot5Life = startRoot5FromFrame (DPair.fst originalRoot4Life) originalRoot4Frame

||| Observe each original final cell and the actual final validity.
export
0 originalRoot45Cells : Root45Cells (DPair.fst originalRoot5Life)
originalRoot45Cells = observeRoot5Life originalRoot4Frame (DPair.snd originalRoot5Life)

||| Extend originalChildTape on its own side. Neither canonicalChildTape
||| nor canonicalRootsTape occurs in this source trajectory.
public export
0 originalRootsTape : Transitions (siblingState 0) (DPair.fst originalRoot5Life)
originalRootsTape = appendTransitions (appendTransitions originalChildTape
  (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (DPair.snd originalRoot4Life)))
  (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (DPair.snd originalRoot5Life))

||| Production support order must be about the original final state.
||| Its membership, completeness and precedence use original cells.
export
0 originalFinalOrder : LinearizesSupport Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
  (DPair.fst originalRoot5Life) [0,3,4,5]
originalFinalOrder = root45Linearizes (DPair.fst originalRoot5Life) originalRoot45Cells

||| Quiet and nonfailed inspect the actual original final registry.
export
0 originalRoot45Health :
  (quiet @{fst fixtureDictionaries} @{snd fixtureDictionaries} (DPair.fst originalRoot5Life) = True,
   noFailedFibers (DPair.fst originalRoot5Life) = True)
originalRoot45Health = root45RegistryChecks (DPair.fst originalRoot5Life) originalRoot45Cells
