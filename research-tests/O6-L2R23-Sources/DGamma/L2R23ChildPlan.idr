module DGamma.L2R23ChildPlan

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R2SmallStates
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6FrontNormal
import DGamma.L2R6Iteration
import DGamma.L2R6IterationObligations
import DGamma.L2R6Phase
import DGamma.L2R10OrdinalData
import DGamma.L2R10UniqueMoveDomain
import DGamma.L2R8NativeWords
import DGamma.L2R11ClassifierSquare
import DGamma.L2R11WordInventory
import DGamma.L2R13TerminalMove
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorTrace
import DGamma.L2R19PhaseStructure
import DGamma.L2R19Root5Passage
import DGamma.L2R20Frontier
import DGamma.L2R22SelectedObservations
import DGamma.L2R23CandidateWord
import DGamma.L2R23SelectedPhase
import DGamma.L2R23SelectedMaximum
import DGamma.L2R18AnchorPassage
import DGamma.L2R18NativePassage
import DGamma.L2R10PhaseScan
import Data.Bool
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off


||| A finite per-child observation program over source labels. It does not
||| authorize/replay any action. Foreign operations leave the selected
||| lookup alone; the only selected operation before release is Retire.
public export
data ChildObservationPlan : {name, key, world, error : Type} -> {value : key -> Type} -> (selected : name) ->
  List (Action name key value world error) -> Fiber name key value world error -> Fiber name key value world error -> Type where
  ChildPlanDone : {name, key, world, error : Type} -> {value : key -> Type} -> {selected : name} ->
    (f : Fiber name key value world error) -> ChildObservationPlan selected [] f f
  ChildPlanOther : {name, key, world, error : Type} -> {value : key -> Type} -> {selected : name} ->
    {f, result : Fiber name key value world error} -> {rest : List (Action name key value world error)} ->
    (action : Action name key value world error) -> (0 foreign : Not (selected = actionOwner action)) ->
    ChildObservationPlan selected rest f result -> ChildObservationPlan selected (action :: rest) f result
  ChildPlanRetire : {name, key, world, error : Type} -> {value : key -> Type} -> {selected : name} ->
    {f, result : Fiber name key value world error} -> {rest : List (Action name key value world error)} ->
    ChildObservationPlan selected rest (retireFiber f) result -> ChildObservationPlan selected (ORetire selected :: rest) f result
