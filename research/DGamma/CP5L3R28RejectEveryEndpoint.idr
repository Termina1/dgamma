module DGamma.CP5L3R28RejectEveryEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureEndpoints
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R28LeftOne
import DGamma.CP5L3R28NoCompatibleRight
import DGamma.CP5L3R28RightReach
import DGamma.Metatheory
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| All raw maps fail at the same actual childful left row. This does not
||| rely on the historical coupling, a closing-scope choice, or A9.
public export
0 l3r28RejectEveryEndpoint : {mapping : RegistrationGenerationBijection Nat} ->
  (tree : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) mapping
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd l3r28RightReach))) ->
  (raw : NameBijection Nat) ->
  SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Void) %search) tree raw -> Void
l3r28RejectEveryEndpoint tree raw candidate = case l3r28LeftOne of
  (cell ** (found, child, component)) => case endpointFiberDisposition (controlsModuloVestigial candidate 1) of
    Left ordinary => readRight cell child component
      (lookupFiber @{the (DecEq Nat) %search} (renameForward raw 1) (registry (DPair.fst l3r28RightReach))) Refl
      (replace {p = \seen => MaybeFiberRelatedBy raw seen
        (lookupFiber @{the (DecEq Nat) %search} (renameForward raw 1) (registry (DPair.fst l3r28RightReach)))} found ordinary)
    Right (Left (vestigial, _)) => rejectVestigial vestigial
    Right (Right (Left (absent, _))) => nothingIsNotJust (trans (sym absent) found)
    Right (Right (Right (vestigial, _))) => rejectVestigial vestigial
  where
    0 rejectVestigial : VestigialEndpointGeneration Nat Void Unit Void (const Unit)
      (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (leftFinalGenerations tree) (leftDeletedGenerations tree) 1 (DPair.fst (l3r7FixtureReach False)) -> Void
    rejectVestigial proofRow = case l3r7FixtureEndpoints False of
      (_, _, _, childPresent, _, _, _, _) => case trans (sym (vestigialHasNoChild proofRow)) childPresent of Refl impossible

    0 readRight : (cell : Fiber Nat Void (const Unit) Unit Void) ->
      fiberParent cell = ChildOf 0 -> fiberComponent cell = l3r7FixtureComponent 1 ->
      (seen : Maybe (Fiber Nat Void (const Unit) Unit Void)) ->
      lookupFiber @{the (DecEq Nat) %search} (renameForward raw 1) (registry (DPair.fst l3r28RightReach)) = seen ->
      MaybeFiberRelatedBy raw (Just cell) seen -> Void
    readRight cell child component (Just peer) found (RenamedPresent related) =
      l3r28NoCompatibleRight (renameForward raw 1) raw cell peer child component found related
