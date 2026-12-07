module DGamma.L2R18PhaseLexMove

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R5Extensional
import DGamma.L2R6Phase
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R10PhaseScan
import DGamma.L2R17LexMeasure
import DGamma.L2R18NativePassage
import Data.List
import Data.List.Elem
import Data.Nat
import Data.Vect
import Decidable.Equality

%default total
%unbound_implicits off

||| Inner progress is strict at the actual selected root. The outer descent
||| can skip a prior root only if its coordinate stays exactly unchanged.
||| Later coordinates need not decrease. This is not an accessibility proof.
public export
data RootLexProgress : {name : Type} -> {count : Nat} ->
  Vect count name -> name -> Vect count Nat -> Vect count Nat -> Type where
  RootLexAt : {name : Type} -> {count : Nat} -> {root : name} -> {roots : Vect count name} ->
    {smaller, larger : Nat} -> {newer, older : Vect count Nat} ->
    LT smaller larger -> RootLexProgress (root :: roots) root (smaller :: newer) (larger :: older)
  RootLexPast : {name : Type} -> {count : Nat} -> {root, prior : name} -> {roots : Vect count name} ->
    {coordinate : Nat} -> {newer, older : Vect count Nat} ->
    RootLexProgress roots root newer older ->
    RootLexProgress (prior :: roots) root (coordinate :: newer) (coordinate :: older)

||| A scanner-scoped native lex step. The left geometry branch uses indexed
||| primitive splits; the right reuses an actual legacy scalar-decreasing
||| native move. The legacy scalar premise is NOT imposed on the left.
public export
record NativePhaseLexMove
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, oldFinal, newFinal : SystemState name key value world error}
  {oldTrace : Transitions initial oldFinal} {newTrace : Transitions initial newFinal}
  (oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value oldTrace)
  (newTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value newTrace)
  {count : Nat} (roots : Vect count name) (older, newer : Vect count Nat) where
  constructor MkNativePhaseLexMove
  selectedRoot : name
  phaseLexGeometry : Either (NativeRootPassage name key world error value oldTrace newTrace)
    (AdmittedDistanceMove name key world error value nameEq keyEq oldTrail newTrail)
  0 phaseLexSelected : either passageRoot movedRoot phaseLexGeometry = selectedRoot
  0 phaseLexOldRootOrder : map catalogRoot (scanRootCatalog 0 oldTrail) = toList roots
  0 phaseLexNewRootOrder : map catalogRoot (scanRootCatalog 0 newTrail) = toList roots
  0 phaseLexOlder : toList (externalRootMeasure nameEq keyEq oldTrail) = toList older
  0 phaseLexNewer : toList (externalRootMeasure nameEq keyEq newTrail) = toList newer
  0 phaseLexProgress : RootLexProgress roots selectedRoot newer older
  0 phaseLexEndpoint : RegistryExtensional name key world error value nameEq oldFinal newFinal
  0 phaseLexOldScan : phaseScanOk nameEq keyEq oldTrail = True
  0 phaseLexNewScan : phaseScanOk nameEq keyEq newTrail = True
  0 phaseLexOldPhases : (entry : RootCatalogEntry name key world error value) ->
    (0 member : Elem entry (scanRootCatalog 0 oldTrail)) ->
    (0 forced : ForcedOnTrace nameEq keyEq oldTrail (catalogOrdinal entry)) ->
    ForcedRootPhase name key world error value nameEq keyEq oldTrail entry
  0 phaseLexNewPhases : (entry : RootCatalogEntry name key world error value) ->
    (0 member : Elem entry (scanRootCatalog 0 newTrail)) ->
    (0 forced : ForcedOnTrace nameEq keyEq newTrail (catalogOrdinal entry)) ->
    ForcedRootPhase name key world error value nameEq keyEq newTrail entry

||| Erase root selection to the existing L2R17 lex relation. This structural
||| proof is independent of the exhausted nested accessibility attempt.
export
0 rootProgressRefinesLex : {name : Type} -> {count : Nat} ->
  {roots : Vect count name} -> {root : name} -> {newer, older : Vect count Nat} ->
  RootLexProgress roots root newer older -> ExternalLexDecrease newer older
rootProgressRefinesLex (RootLexAt smaller) = ExternalEarlierLess smaller
rootProgressRefinesLex (RootLexPast later) = ExternalEarlierEqual (rootProgressRefinesLex later)
