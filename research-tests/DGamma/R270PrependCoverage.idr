module DGamma.R270PrependCoverage

import DGamma.Calculus
import DGamma.CP3
import DGamma.R239PhysicalTail
import DGamma.R268ContiguousRibbon
import DGamma.R268ImageRibbon
import DGamma.R270RibbonCoverage

%default total
%unbound_implicits off

||| Lift genuine tail coverage: the front equality and the tail's own
||| first equality determine the successor equation, without inspection.
public export
0 r270PrependCoverage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {at, start : Nat} -> {request : Action name key value world error} -> {tag : RuleTag} ->
  (first : R239MeasuredSite request tag at tape) -> {points : List Nat} ->
  (tail : R268ImageRibbon tape points) -> at = start -> R270RibbonCoverage (S start) tail ->
  R270RibbonCoverage start (R268ImageThen first tail)
r270PrependCoverage first R268ImagesEnd exact () = (exact, R268ContiguousLast first)
r270PrependCoverage first (R268ImageThen _ _) exact (nextAt, covered) =
  (exact, R268ContiguousNext first (trans (cong S exact) (sym nextAt)) covered)
