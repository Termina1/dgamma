module DGamma.R265ObserveCoreHead

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R263SourceBodyCut
import DGamma.R264CoreCell
import DGamma.R264CoreCut
import DGamma.R264InteriorSource
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Use a native head split, not a label search: transport OccursHere
||| onto the residual core and ask its own checked row reader.
public export
0 r265ObserveCoreHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, boundary, final : SystemState name key value world error} ->
  {word : List (Action name key value world error, RuleTag)} ->
  {core : Transitions first boundary} -> {bundle : Transitions boundary final} ->
  {cut : R263SourceBodyCut (appendTransitions core bundle) word} ->
  (inside : R264InteriorSource nameEq keyEq owner core bundle cut) ->
  {next : SystemState name key value world error} ->
  (edge : Transition (innerState (innerCoreCut inside)) next) -> (rest : Transitions next boundary) ->
  MoreTransitions edge rest = coreResidue (innerCoreCut inside) -> R264CoreCell nameEq keyEq owner edge
r265ObserveCoreHead inside edge rest exact =
  readResidualCell inside (replace {p = OccursIn edge} exact OccursHere)
