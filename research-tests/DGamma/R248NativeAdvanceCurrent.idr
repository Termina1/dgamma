module DGamma.R248NativeAdvanceCurrent

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionGenerationScan
import DGamma.R248ScanThroughOccurrence
import Decidable.Equality

%default total
%unbound_implicits off

||| Native Advance does not itself insert, remove or re-stamp a generation;
||| each history keeps its own generation environment at this checked edge.
public export
0 r248NativeAdvanceCurrent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {actor : name} -> (hit : LocatedActionOccurrence (LAdvance actor) tape) ->
  scanFinalLive (scanGenerations nameEq Z [] (appendTransitions (beforeActionOccurrence hit)
    (MoreTransitions (locatedTransition hit) NoTransitions))) =
  scanFinalLive (scanGenerations nameEq Z [] (beforeActionOccurrence hit))
r248NativeAdvanceCurrent nameEq hit = r248ScanThroughOccurrence nameEq hit
