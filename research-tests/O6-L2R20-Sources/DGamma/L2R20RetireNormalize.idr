module DGamma.L2R20RetireNormalize

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5CurrentCut
import DGamma.L2R5RootCatalog
import DGamma.L2R5Extensional
import DGamma.L2R5ExtensionalRetire
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R8NativeWords
import DGamma.L2R10PhaseScan
import DGamma.L2R18NativePassage
import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireProgress
import DGamma.L2R20RetireScans
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| All structural phases of one actual checked trail. No scan-acceptance
||| predicate is substituted for the native interval inhabitants.
public export
RetireSchedulePhaseFamily : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  DecEq name -> DecEq key -> DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace -> Type
RetireSchedulePhaseFamily {name} {key} {world} {error} {value} nameEq keyEq trail =
  (item : RootCatalogEntry name key world error value) ->
  (0 member : Elem item (scanRootCatalog 0 trail)) ->
  (0 forced : ForcedOnTrace nameEq keyEq trail (catalogOrdinal item)) ->
  ForcedRootPhase name key world error value nameEq keyEq trail item
