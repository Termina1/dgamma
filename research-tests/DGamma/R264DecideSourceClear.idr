module DGamma.R264DecideSourceClear

import DGamma.Calculus
import DGamma.CP3
import DGamma.R262ExteriorViolation
import DGamma.R262InspectExterior
import DGamma.R263SourceBodyCut
import DGamma.R264AttachedCut
import DGamma.R264DecideInteriorClear
import DGamma.R264SourceFinish
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Bare source bodies use the old literal residue inspection. Attached
||| bodies use the native split: the boundary is clear outright, whereas
||| the strict interior can still return a genuine lifecycle interruption.
public export
0 r264DecideSourceClear : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {keyEq : DecEq key} -> (owner : name) ->
  {first, final : SystemState name key value world error} -> {body : Transitions first final} ->
  {word : List (Action name key value world error, RuleTag)} ->
  {cut : R263SourceBodyCut body word} -> R264SourceFinish nameEq keyEq owner cut ->
  Either (R262ExteriorViolation owner (sourceResidue cut)) (NoLifecycleBy owner (sourceResidue cut))
r264DecideSourceClear nameEq owner {cut} (R264BareSourceFinish _) =
  r262InspectExterior nameEq owner (sourceResidue cut)
r264DecideSourceClear nameEq owner (R264AttachedSourceFinish _ bundle _ ordered placement _) = case placement of
  R264StrictInterior inside => r264DecideInteriorClear nameEq owner bundle ordered inside
  R264CoincidentBoundary _ _ clear => Right clear
