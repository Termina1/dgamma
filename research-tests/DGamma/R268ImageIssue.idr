module DGamma.R268ImageIssue

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.R239PhysicalTail
import DGamma.R268ImageRibbon

%default total
%unbound_implicits off

||| First failure of contiguity in the actual mapped roster. Only proven
||| successor pairs can precede the reported pair. A gap carries the
||| unknown native edge at the very first skipped ordinal.
public export
data R268ImageIssue : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {points : List Nat} -> R268ImageRibbon tape points -> Type where
  R268ImagesGap : {name, key, world, error : Type} -> {value : key -> Type} ->
    {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
    {left, right : Nat} -> {points : List Nat} -> {tail : R268ImageRibbon tape points} ->
    {leftAction, rightAction : Action name key value world error} -> {leftTag, rightTag : RuleTag} ->
    (first : R239MeasuredSite leftAction leftTag left tape) ->
    (second : R239MeasuredSite rightAction rightTag right tape) ->
    (0 gap : LT (S left) right) -> O19OccurrenceAt name key world error value tape (S left) ->
    R268ImageIssue (R268ImageThen first (R268ImageThen second tail))
  R268ImagesOutOfOrder : {name, key, world, error : Type} -> {value : key -> Type} ->
    {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
    {left, right : Nat} -> {points : List Nat} -> {tail : R268ImageRibbon tape points} ->
    {leftAction, rightAction : Action name key value world error} -> {leftTag, rightTag : RuleTag} ->
    (first : R239MeasuredSite leftAction leftTag left tape) ->
    (second : R239MeasuredSite rightAction rightTag right tape) ->
    (0 order : LTE right left) -> R268ImageIssue (R268ImageThen first (R268ImageThen second tail))
  R268IssueAfterAdjacent : {name, key, world, error : Type} -> {value : key -> Type} ->
    {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
    {left, right : Nat} -> {points : List Nat} -> {tail : R268ImageRibbon tape (right :: points)} ->
    {request : Action name key value world error} -> {tag : RuleTag} ->
    (first : R239MeasuredSite request tag left tape) -> (0 step : S left = right) ->
    R268ImageIssue tail -> R268ImageIssue (R268ImageThen first tail)
