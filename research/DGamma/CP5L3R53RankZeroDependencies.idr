module DGamma.CP5L3R53RankZeroDependencies

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R53DemandInstallation
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Rank zero admits no committed dependency in a reached Active pair:
||| a declared head would produce an actual provider strictly below zero.
public export
0 l3r53RankZeroDependencies :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions first endL} -> {tapeR : Transitions first endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} -> {actor : name} ->
  {component : Component key value world error} -> {parentL : Parent name} -> {bitL : Bool} ->
  {tableL : OwnedTable key value (componentProvisions component)} ->
  {undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {viewL : View name (dependencies (componentDependencies component))} ->
  (pair : L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL) ->
  L3R43PortableStaticDemand inputs -> (protocol : RegistrationProtocol key value world error) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  RegistrationDiscipline protocol nameEq tapeL -> RegistrationDiscipline protocol nameEq tapeR ->
  registryWellFormed @{nameEq} @{keyEq} first = True -> bindings (registry first) = [] ->
  quiet @{nameEq} @{keyEq} endL = True -> quiet @{nameEq} @{keyEq} endR = True ->
  noFailedFibers endL = True -> noFailedFibers endR = True ->
  TraceComponentsTotal nameEq keyEq tapeL -> TraceComponentsTotal nameEq keyEq tapeR ->
  registrationRank protocol component = Just Z -> dependencies (componentDependencies component) = []
l3r53RankZeroDependencies {key} {component}
    pair demand protocol alignedL alignedR disciplineL disciplineR valid empty quietL quietR noFailureL noFailureR
    totalL totalR atZero = inspect (dependencies (componentDependencies component)) Refl
  where
    0 impossibleLower : {lower : Nat} -> LT lower Z -> Void
    impossibleLower _ impossible

    0 inspect : (declared : List key) -> dependencies (componentDependencies component) = declared ->
      dependencies (componentDependencies component) = []
    inspect [] exact = exact
    inspect (wanted :: other) exact =
      case l3r53DemandInstallation pair demand protocol alignedL alignedR disciplineL disciplineR valid empty quietL quietR
        noFailureL noFailureR totalL totalR wanted (replace {p = Elem wanted} (sym exact) Here) of
        (_ ** _ ** _ ** _ ** _ ** _ ** _ ** _ ** lower ** _ ** (_, rank, below, _, _)) =>
          void (impossibleLower (replace {p = LT lower} (justInjective (trans (sym rank) atZero)) below))
