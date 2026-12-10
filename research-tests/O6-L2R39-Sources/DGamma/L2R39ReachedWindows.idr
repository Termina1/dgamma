module DGamma.L2R39ReachedWindows

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R33LeafBlocks
import DGamma.L2R33NativeCoverage
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R36PlacedPair
import DGamma.L2R36SiblingCells
import DGamma.L2R38ExactAppend
import DGamma.L2R38ReturnedRoot4At
import DGamma.L2R38Root45Append
import DGamma.L2R38ActualRoot45
import DGamma.L2R38Root4Frame
import DGamma.L2R38PairedRoot4Frame
import DGamma.L2R38Root45Cells
import DGamma.L2R38PairedRoot45Cells
import DGamma.L2R39CellReadback
import DGamma.L2R39RosterActivity
import DGamma.L2R39ReturnedParentBlock
import DGamma.L2R39LeafBlock
import DGamma.L2R39ExtendedWindow
import DGamma.L2R39ReleaseCoverage
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The BA path index of Root45Integration, written on the actual run.
public export
0 reachedBA45 : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  (step5 : Root5OnStage (root4Appended run)) ->
  Transitions (siblingState 0) (afterReachedLeaf (root5InRoot45 step5))
reachedBA45 run step5 = appendTransitions (appendTransitions (priorReturnedBA run)
  (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root4Appended run))))
  (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root5InRoot45 step5)))
