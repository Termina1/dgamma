module DGamma.R268ReadImageWindow

import DGamma.Calculus
import DGamma.CP3
import DGamma.R239PhysicalTail
import DGamma.R268BeforeMeasured
import DGamma.R268ConsumeWord
import DGamma.R268ContiguousRibbon
import DGamma.R268ContiguousWord
import DGamma.R268ImageRibbon
import DGamma.R268NativeCut
import DGamma.R268ReadWord
import DGamma.R268RibbonWord

%default total
%unbound_implicits off

||| Take the first mapped native cut and consume precisely the contiguous
||| image run. The split still accounts for the complete original tape.
public export
0 r268ReadImageWindow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> (tape : Transitions initial final) ->
  {at : Nat} -> {points : List Nat} -> {request : Action name key value world error} -> {tag : RuleTag} ->
  (first : R239MeasuredSite request tag at tape) -> (tail : R268ImageRibbon tape points) ->
  R268ContiguousRibbon (R268ImageThen first tail) ->
  R268ReadWord (cutBack (r268BeforeMeasured first)) (r268RibbonWord (R268ImageThen first tail))
r268ReadImageWindow tape {at} first tail contiguous =
  r268ConsumeWord tape (cutFront (r268BeforeMeasured first)) (cutBack (r268BeforeMeasured first))
    (cutExact (r268BeforeMeasured first)) at (cutWidth (r268BeforeMeasured first)) (r268ContiguousWord contiguous)
