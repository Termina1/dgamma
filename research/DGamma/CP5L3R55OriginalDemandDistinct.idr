module DGamma.CP5L3R55OriginalDemandDistinct

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R52MappedProviderReads
import DGamma.CP5L3R52OriginalRankedProvider
import DGamma.CP5L3R52ViewProviderAt
import DGamma.CP5L3R55StrictRanksDistinct
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| At each literal dependency position, R52's ranked providers for the
||| actual Active pair differ from their own consumers' physical names.
public export
0 l3r55OriginalDemandDistinct :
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
  (wanted : key) -> (position : Elem wanted (dependencies (componentDependencies component))) ->
  ( Not (l3r52ViewProviderAt viewL position = actor),
    Not (l3r52ViewProviderAt (peerUndoView pair) position = renameForward (currentNameBijection (endpointRenaming inputs)) actor) )
l3r55OriginalDemandDistinct {nameEq} {inputs} {endL} {endR} {actor} {component} {parentL} {bitL} {tableL} {undoL} {viewL}
    pair demand protocol alignedL alignedR disciplineL disciplineR valid empty quietL quietR noFailureL noFailureR
    totalL totalR wanted position =
  case l3r52OriginalRankedProvider pair demand protocol alignedL alignedR disciplineL disciplineR
    valid empty quietL quietR noFailureL noFailureR totalL totalR wanted position of
    (reads ** lower ** upper ** (rankL, rankR, rankC, below)) =>
      ( l3r55StrictRanksDistinct nameEq protocol endL (l3r52ViewProviderAt viewL position) actor
          (stableValueFiber (leftProviderSnapshot reads)) (MkFiber component parentL bitL tableL (Active undoL viewL))
          (stableValueFound (leftProviderSnapshot reads)) (originalUndoLookup (leftOriginalUndo pair)) lower upper rankL rankC below,
        l3r55StrictRanksDistinct nameEq protocol endR (l3r52ViewProviderAt (peerUndoView pair) position)
          (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (stableValueFiber (rightProviderSnapshot reads))
          (MkFiber component (peerUndoParent pair) (peerUndoBit pair) (peerUndoTable pair) (Active (peerStoredUndo pair) (peerUndoView pair)))
          (stableValueFound (rightProviderSnapshot reads)) (originalUndoLookup (rightOriginalUndo pair)) lower upper rankR rankC below )
