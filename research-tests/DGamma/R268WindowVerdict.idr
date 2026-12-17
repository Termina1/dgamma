module DGamma.R268WindowVerdict

import DGamma.Calculus
import DGamma.CP3
import DGamma.R268BeforeMeasured
import DGamma.R268ContiguousRibbon
import DGamma.R268ImageIssue
import DGamma.R268ImageRibbon
import DGamma.R268NativeCut
import DGamma.R268ReadWord
import DGamma.R268RibbonWord

%default total
%unbound_implicits off

||| An empty roster has no first cut. A nonempty one has either a real
||| first issue or complete site coverage and a literal native split.
public export
0 R268WindowVerdict : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {points : List Nat} -> R268ImageRibbon tape points -> Type
R268WindowVerdict R268ImagesEnd = Unit
R268WindowVerdict ribbon@(R268ImageThen first _) = Either (R268ImageIssue ribbon)
  (R268ContiguousRibbon ribbon, R268ReadWord (cutBack (r268BeforeMeasured first)) (r268RibbonWord ribbon))
