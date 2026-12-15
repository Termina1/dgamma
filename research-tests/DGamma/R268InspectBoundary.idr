module DGamma.R268InspectBoundary

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.R239PhysicalTail
import DGamma.R268BeforeMeasured
import DGamma.R268BoundaryObservation
import DGamma.R268CompareAt
import DGamma.R268LocateBefore
import DGamma.R268NativeCut
import DGamma.R268SameCutTail

%default total
%unbound_implicits off

||| Inspect the actual measured first cell. A strict gap reselects its
||| very first skipped ordinal, with the transition's own native split.
public export
0 r268InspectBoundary : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> (tape : Transitions initial final) ->
  {request : Action name key value world error} -> {tag : RuleTag} -> {at, expected : Nat} ->
  (cut : R268NativeCut tape expected) -> (image : R239MeasuredSite request tag at tape) ->
  R268BoundaryObservation cut image
r268InspectBoundary tape {at} {expected} cut image = case r268CompareAt at expected of
  Left earlier => R268ImageBeforeCut earlier
  Right (Left same) => R268ImageAtCut (sym same) (r268Same cut image (sym same))
  Right (Right later) => R268ImageAfterCut later (r268LocateBefore tape expected later image)
  where
    0 r268Same : (left : R268NativeCut tape expected) -> (right : R239MeasuredSite request tag at tape) -> expected = at ->
      the (state : SystemState name key value world error ** Transitions state final)
        (cutState left ** cutBack left) = (cutState (r268BeforeMeasured right) ** cutBack (r268BeforeMeasured right))
    r268Same left right same = r268SameCutTail left (r268BeforeMeasured right) same
