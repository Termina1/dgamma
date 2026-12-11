module DGamma.L2R47LeafWindows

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
import DGamma.L2R27Program
import DGamma.L2R36SiblingCells
import DGamma.L2R38Root4Frame
import DGamma.L2R38Root45Cells
import DGamma.L2R39CellReadback
import DGamma.L2R39RosterActivity
import DGamma.L2R39LeafBlock
import DGamma.L2R47Route

%default total
%unbound_implicits off

||| Child3 stays a child of Parent0 at the actual checked Finish.
export
0 childFinishInstalled : installedAt @{fst fixtureDictionaries} 3 (earlyApplicationFinal canonicalNeutralFinish) = True
childFinishInstalled = snd (activeInstalledAtFromCell (fst fixtureDictionaries) 3 (earlyApplicationFinal canonicalNeutralFinish)
  (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView))
  (finishedChildCell canonicalFinishedCells) Refl)

||| Root4's own checked Finish cell is installed before Root5 begins.
export
0 root4FinishInstalled : installedAt @{fst fixtureDictionaries} 4 (DPair.fst canonicalRoot4Life) = True
root4FinishInstalled = snd (activeInstalledAtFromCell (fst fixtureDictionaries) 4 (DPair.fst canonicalRoot4Life)
  (setFiberLifecycle (freshFiber (anchorComponent True) Root) (Active id EmptyView))
  (root4CheckedActive canonicalRoot4Frame) Refl)

||| A roster member selects a full actual final cell, not a purported
||| consequence of roster membership alone.
export
0 finalRosterActivity : (n : Nat) -> (0 member : Elem n [0,3,4,5]) ->
  (supportedActiveAt @{fst fixtureDictionaries} n (DPair.fst canonicalRoot5Life) = True,
   installedAt @{fst fixtureDictionaries} n (DPair.fst canonicalRoot5Life) = True)
finalRosterActivity n member = root45RosterActivity (DPair.fst canonicalRoot5Life) canonicalRoot45Cells n member
