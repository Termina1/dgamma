module DGamma.L2R23SelectedMaximum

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

||| Every actually scanned release is STRICTLY before the bound. This
||| finite extremum argument needs no equality of entire release lists.
export
0 releaseMemberStrictlyBefore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) -> (offset, bound : Nat) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (ord : Nat) -> (0 found : Elem ord (scanReleaseOrdinals ne ke comp offset bound trail)) -> LT ord bound
releaseMemberStrictlyBefore ne ke comp offset bound (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) ord found = absurd found
releaseMemberStrictlyBefore ne ke comp offset bound
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired sourceNe sourceKe action tag checked) rest tail) ord found =
  seen ((offset < bound) && ownChildReleaseStep ne ke comp source action) Refl found
  where
    0 fromLT : (x,y : Nat) -> (0 truth : (x < y) = True) -> LT x y
    fromLT Z Z truth = absurd truth
    fromLT Z (S y) truth = LTESucc LTEZero
    fromLT (S x) Z truth = absurd truth
    fromLT (S x) (S y) truth = LTESucc (fromLT x y truth)
    0 headOrTail : (n : Nat) -> (0 ltHead : LT offset bound) ->
      (0 present : Elem n (offset :: scanReleaseOrdinals ne ke comp (S offset) bound tail)) -> LT n bound
    headOrTail _ ltHead Here = ltHead
    headOrTail n ltHead (There later) = releaseMemberStrictlyBefore ne ke comp (S offset) bound tail n later
    0 seen : (bit : Bool) -> (0 exact : ((offset < bound) && ownChildReleaseStep ne ke comp source action) = bit) ->
      (0 member : Elem ord (scanReleaseOrdinals ne ke comp offset bound
        (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired sourceNe sourceKe action tag checked) rest tail))) -> LT ord bound
    seen False exact member = releaseMemberStrictlyBefore ne ke comp (S offset) bound tail ord (replace {p = Elem ord} (rewrite exact in Refl) member)
    seen True exact member = headOrTail ord
      (fromLT offset bound (boolAndLeft (offset < bound) (ownChildReleaseStep ne ke comp source action) exact))
      (replace {p = Elem ord} (rewrite exact in Refl) member)
