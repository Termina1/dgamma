module DGamma.CP5L3R65ActiveFromRight

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R46OriginalActiveAgreement
import DGamma.CP5L3R47ActiveAtLookup
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5L3R65Capital
import DGamma.CP5L3R65ReadActiveRow
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Use R46 backwards at the actual raw preimage, then inspect that left
||| lookup. No left owner is guessed from the right component or program.
public export
0 l3r65ActiveFromRight :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) -> L3R65Capital inputs ->
  (rightActor : name) -> L3R65ActiveRow nameEq endR rightActor ->
  L3R65ActiveRow nameEq endL (renameBackward (currentNameBijection (endpointRenaming inputs)) rightActor)
l3r65ActiveFromRight {nameEq} {endL} {endR} inputs cap rightActor (MkL3R65ActiveRow component parent bit table undo view found) =
  l3r65ReadActiveRow nameEq endL (renameBackward (currentNameBijection (endpointRenaming inputs)) rightActor)
    (trans (l3r46OriginalActiveAgreement inputs (originalDemand cap) (originalProtocol cap)
      (originalAlignedL cap) (originalAlignedR cap) (originalDisciplineL cap) (originalDisciplineR cap)
      (originalValid cap) (originalEmpty cap) (originalQuietL cap) (originalQuietR cap)
      (originalNoFailureL cap) (originalNoFailureR cap) (originalTotalL cap) (originalTotalR cap)
      (renameBackward (currentNameBijection (endpointRenaming inputs)) rightActor))
      (trans (cong (\owner => supportedActiveAt @{nameEq} owner endR)
        (renameRightInverse (currentNameBijection (endpointRenaming inputs)) rightActor))
        (l3r47ActiveAtLookup nameEq endR rightActor (MkFiber component parent bit table (Active undo view)) found)))
