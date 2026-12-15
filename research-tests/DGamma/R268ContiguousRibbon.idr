module DGamma.R268ContiguousRibbon

import DGamma.Calculus
import DGamma.CP3
import DGamma.R239PhysicalTail
import DGamma.R268ImageRibbon

%default total
%unbound_implicits off

||| Coverage of a nonempty image roster, one successor equation per pair.
||| The index retains the exact measured sites, not just a list of labels.
public export
data R268ContiguousRibbon : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {left : Nat} -> {points : List Nat} -> R268ImageRibbon tape (left :: points) -> Type where
  R268ContiguousLast : {name, key, world, error : Type} -> {value : key -> Type} ->
    {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
    {left : Nat} -> {request : Action name key value world error} -> {tag : RuleTag} ->
    (site : R239MeasuredSite request tag left tape) -> R268ContiguousRibbon (R268ImageThen site R268ImagesEnd)
  R268ContiguousNext : {name, key, world, error : Type} -> {value : key -> Type} ->
    {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
    {left, right : Nat} -> {points : List Nat} -> {tail : R268ImageRibbon tape (right :: points)} ->
    {request : Action name key value world error} -> {tag : RuleTag} ->
    (site : R239MeasuredSite request tag left tape) -> (0 step : S left = right) ->
    R268ContiguousRibbon tail -> R268ContiguousRibbon (R268ImageThen site tail)
