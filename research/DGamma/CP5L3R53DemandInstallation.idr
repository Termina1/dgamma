module DGamma.CP5L3R53DemandInstallation

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R48ReadOriginalUndoPair
import DGamma.CP5L3R52MappedProviderReads
import DGamma.CP5L3R52OriginalRankedProvider
import DGamma.CP5L3R52ViewProviderAt
import DGamma.CP5L3R53OwnedProviderRead
import DGamma.CP5L3R53QuietActiveProvider
import DGamma.Metatheory
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Descend through the real committed dependency at this position to the
||| provider's two surviving installed programs. The two successful table
||| reads are identified individually, not with one another.
public export
0 l3r53DemandInstallation :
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
  (reads : L3R52MappedProviderReads nameEq keyEq (currentNameBijection (endpointRenaming inputs)) endL endR wanted
      (l3r52ViewProviderAt viewL position) (l3r52ViewProviderAt (peerUndoView pair) position) **
    providerComponent : Component key value world error ** providerParent : Parent name ** providerBit : Bool **
    providerTable : OwnedTable key value (componentProvisions providerComponent) **
    providerUndo : (LocalState key value world (componentProvisions providerComponent) -> LocalState key value world (componentProvisions providerComponent)) **
    providerView : View name (dependencies (componentDependencies providerComponent)) **
    providerBodies : L3R48OriginalUndoPair inputs (l3r52ViewProviderAt viewL position) providerComponent
      providerParent providerBit providerTable providerUndo providerView **
    lower : Nat ** upper : Nat **
    ( registrationRank protocol providerComponent = Just lower,
      registrationRank protocol component = Just upper,
      LT lower upper,
      lookupBinding @{keyEq} wanted (ownedValues providerTable) = Just (leftProviderValue reads),
      lookupBinding @{keyEq} wanted (ownedValues (peerUndoTable providerBodies)) = Just (rightProviderValue reads) ))
l3r53DemandInstallation {value} {world} {error} {nameEq} {keyEq} {endR} {inputs} {viewL}
    pair demand protocol alignedL alignedR disciplineL disciplineR valid empty quietL quietR noFailureL noFailureR
    totalL totalR wanted position =
  case l3r52OriginalRankedProvider pair demand protocol alignedL alignedR disciplineL disciplineR
    valid empty quietL quietR noFailureL noFailureR totalL totalR wanted position of
    (reads ** lower ** upper ** (rank, _, consumerRank, decreases)) =>
      case l3r53QuietActiveProvider (leftProviderSnapshot reads) quietL of
        (providedBy ** parent ** bit ** table ** undo ** view ** (shape, found, valueFound)) =>
          case l3r48ReadOriginalUndoPair inputs demand protocol alignedL alignedR disciplineL disciplineR valid empty
            quietL quietR noFailureL noFailureR totalL totalR (l3r52ViewProviderAt viewL position)
            providedBy parent bit table undo view found of
            providerBodies =>
              (reads ** providedBy ** parent ** bit ** table ** undo ** view ** providerBodies ** lower ** upper **
                ( trans (sym (cong (\cell => registrationRank protocol (fiberComponent cell)) shape)) rank,
                  consumerRank, decreases, valueFound,
                  trans (sym (l3r53OwnedProviderRead nameEq keyEq
                    (renameForward (currentNameBijection (endpointRenaming inputs)) (l3r52ViewProviderAt viewL position))
                    wanted endR (MkFiber providedBy (peerUndoParent providerBodies) (peerUndoBit providerBodies) (peerUndoTable providerBodies)
                      (Active (peerStoredUndo providerBodies) (peerUndoView providerBodies))) (originalUndoLookup (rightOriginalUndo providerBodies))))
                    (trans (cong (\selected => providerValueAt @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
                      selected wanted endR) (mappedProvider reads)) (stableValuePresent (rightProviderSnapshot reads))) ))
