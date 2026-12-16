module DGamma.L2R110OriginalScannerRefusal

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R7Classifier
import DGamma.L2R10PhaseScan
import DGamma.L2R72ResearchTrail

%default total
%unbound_implicits off

||| Why the original scanner gate stopped, on its own trail and located
||| Root ordinal. A phase rejection follows a successful forcing read.
public export
data OriginalScannerRefusal : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> DecEq key -> {0 a, z : SystemState name key value world error} -> {0 original : Transitions a z} ->
  (0 trail : DGamma.CP3.AvailabilityTrace name key world error value original) -> Nat -> Type where
  OriginalNotForced : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
    {0 a, z : SystemState name key value world error} -> {0 original : Transitions a z} ->
    {0 trail : DGamma.CP3.AvailabilityTrace name key world error value original} -> {0 slot : Nat} ->
    (0 absent : Not (ForcedOnTrace ne ke (researchTrail trail) slot)) -> OriginalScannerRefusal ne ke trail slot
  OriginalPhaseRejected : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
    {0 a, z : SystemState name key value world error} -> {0 original : Transitions a z} ->
    {0 trail : DGamma.CP3.AvailabilityTrace name key world error value original} -> {0 slot : Nat} ->
    (0 forced : ForcedOnTrace ne ke (researchTrail trail) slot) ->
    (0 failed : phaseScanOk ne ke (researchTrail trail) = False) -> OriginalScannerRefusal ne ke trail slot
