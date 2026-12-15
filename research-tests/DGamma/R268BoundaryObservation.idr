module DGamma.R268BoundaryObservation

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.R239PhysicalTail
import DGamma.R268BeforeMeasured
import DGamma.R268NativeCut

%default total
%unbound_implicits off

||| Position of the first image relative to the measured owner boundary.
||| At equality retain the dependent state and suffix equality. A later
||| image has a genuine intervening cell at the boundary, not a filler.
public export
data R268BoundaryObservation : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {request : Action name key value world error} -> {tag : RuleTag} -> {at, expected : Nat} ->
  R268NativeCut tape expected -> R239MeasuredSite request tag at tape -> Type where
  R268ImageBeforeCut :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
    {request : Action name key value world error} -> {tag : RuleTag} -> {at, expected : Nat} ->
    {cut : R268NativeCut tape expected} -> {image : R239MeasuredSite request tag at tape} ->
    (0 earlier : LT at expected) -> R268BoundaryObservation cut image
  R268ImageAtCut :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
    {request : Action name key value world error} -> {tag : RuleTag} -> {at, expected : Nat} ->
    {cut : R268NativeCut tape expected} -> {image : R239MeasuredSite request tag at tape} ->
    (0 same : expected = at) ->
    (0 suffix : the (state : SystemState name key value world error ** Transitions state final)
      (cutState cut ** cutBack cut) = (cutState (r268BeforeMeasured image) ** cutBack (r268BeforeMeasured image))) ->
    R268BoundaryObservation cut image
  R268ImageAfterCut :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
    {request : Action name key value world error} -> {tag : RuleTag} -> {at, expected : Nat} ->
    {cut : R268NativeCut tape expected} -> {image : R239MeasuredSite request tag at tape} ->
    (0 later : LT expected at) -> O19OccurrenceAt name key world error value tape expected ->
    R268BoundaryObservation cut image
