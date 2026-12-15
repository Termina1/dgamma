module DGamma.R266ContinueSource

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R263SourceBodyCut
import DGamma.R264AttachedCut
import DGamma.R264CoreCut
import DGamma.R264InteriorSource
import DGamma.R264SourceFinish
import DGamma.R266ContinuationFor
import DGamma.R266RunResidualPrefix
import DGamma.R266SeedCoreSites
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the original strict-interior readback as the sole source of cells.
||| The supplied seed transport places each cell on the real starting tape.
public export
0 r266ContinueSource : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, end, outer : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  {word : List (Action name key value world error, RuleTag)} -> {body : Transitions start end} ->
  {cut : R263SourceBodyCut body word} -> (original : R264SourceFinish nameEq keyEq owner cut) ->
  (outside : Transitions end outer) ->
  (0 transport : {request : Action name key value world error} -> {tag : RuleTag} -> {offset : Nat} ->
    R239MeasuredSite request tag offset (appendTransitions (sourceResidue cut) outside) ->
    R239MeasuredSite request tag (S position + offset) (cursorTrace (rootCursor old))) ->
  R266ContinuationFor old original
r266ContinueSource old (R264BareSourceFinish _) outside transport = ()
r266ContinueSource old (R264AttachedSourceFinish _ _ _ _ (R264CoincidentBoundary _ _ _) _) outside transport = ()
r266ContinueSource {owner} old (R264AttachedSourceFinish _ _ _ _ (R264StrictInterior inside) _) outside transport =
  r266RunResidualPrefix owner old (coreResidue (innerCoreCut inside)) (transitionCount (coreResidue (innerCoreCut inside)))
    reflexive (readResidualCell inside) (r266SeedCoreSites inside outside transport)
