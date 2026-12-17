module DGamma.R248ScanThroughOccurrence

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionGenerationScan
import DGamma.R248ScanConcat
import Decidable.Equality

%default total
%unbound_implicits off

||| Independently scan the real pre-cut and the real prefix including this
||| cell. Authenticate its exact update from the located native label.
public export
0 r248ScanThroughOccurrence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action tape) ->
  scanFinalLive (scanGenerations nameEq Z [] (appendTransitions (beforeActionOccurrence hit)
    (MoreTransitions (locatedTransition hit) NoTransitions))) =
  advanceGenerationEnvironment @{nameEq} (scanFinalOrdinal (scanGenerations nameEq Z [] (beforeActionOccurrence hit)))
    action (scanFinalLive (scanGenerations nameEq Z [] (beforeActionOccurrence hit)))
r248ScanThroughOccurrence nameEq
    (MkLocatedActionOccurrence _ _ front (Fired stepNameEq stepKeyEq request tag checked) _ label _) =
  trans (snd (r248ScanConcat nameEq Z [] front (MoreTransitions (Fired stepNameEq stepKeyEq request tag checked) NoTransitions)))
    (cong (\selected => advanceGenerationEnvironment @{nameEq} (scanFinalOrdinal (scanGenerations nameEq Z [] front))
      selected (scanFinalLive (scanGenerations nameEq Z [] front))) label)
