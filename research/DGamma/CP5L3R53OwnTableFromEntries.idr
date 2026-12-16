module DGamma.CP5L3R53OwnTableFromEntries

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R52ResolveSuccessfulEntries
import DGamma.CP5L3R52ViewProviderAt
import DGamma.CP5L3R53OriginalOwnTableRun
import DGamma.CP5L3R53OwnTableObservation
import DGamma.CP5L3R53OwnTableRun
import DGamma.CP5L3R53OwnTableRunAgreement
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Factor one actor's endpoint calculation through the successful entries
||| of its capability. Neither a full capability nor a final table is
||| supplied as an equality premise.
public export
0 l3r53OwnTableFromEntries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, endL, endR : SystemState name key value world error} -> {tapeL : Transitions first endL} -> {tapeR : Transitions first endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} ->
  {component : Component key value world error} -> {parentL : Parent name} -> {bitL : Bool} ->
  {tableL : OwnedTable key value (componentProvisions component)} ->
  {undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {viewL : View name (dependencies (componentDependencies component))} ->
  (pair : L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  registryWellFormed @{nameEq} @{keyEq} first = True ->
  ownedValues (nativeSeedTable (leftOriginalUndo pair)) = ownedValues (nativeSeedTable (rightOriginalUndo pair)) ->
  ((step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
    Elem step (componentProgram component) -> L3R53OwnTableObservation keyEq step) ->
  ((wanted : key) -> (position : Elem wanted (dependencies (componentDependencies component))) -> (provided : value wanted **
    ( providerValueAt @{nameEq} @{keyEq} (l3r52ViewProviderAt viewL position) wanted endL = Just provided,
      providerValueAt @{nameEq} @{keyEq} (l3r52ViewProviderAt (peerUndoView pair) position) wanted endR = Just provided ))) ->
  ownedValues tableL = ownedValues (peerUndoTable pair)
l3r53OwnTableFromEntries {nameEq} {keyEq} {endL} {endR} {component} {viewL} {tableL}
    pair alignedL alignedR valid seedSame observe entries =
  case l3r52ResolveSuccessfulEntries nameEq keyEq (dependencies (componentDependencies component)) endL endR viewL (peerUndoView pair) entries of
    (shared ** (readL, readR)) =>
      case l3r53OriginalOwnTableRun (leftOriginalUndo pair) alignedL valid of
        (_ ** (actualL, runL)) => case l3r53OriginalOwnTableRun (rightOriginalUndo pair) alignedR valid of
          (_ ** (actualR, runR)) => l3r53OwnTableRunAgreement observe
            (replace {p = \cap => L3R53OwnTableRun keyEq component cap (componentProgram component)
              (ownedValues (nativeSeedTable (leftOriginalUndo pair))) (ownedValues tableL)}
              (justInjective (trans (sym actualL) readL)) runL)
            (replace {p = \seed => L3R53OwnTableRun keyEq component shared (componentProgram component)
              seed (ownedValues (peerUndoTable pair))} (sym seedSame)
              (replace {p = \cap => L3R53OwnTableRun keyEq component cap (componentProgram component)
                (ownedValues (nativeSeedTable (rightOriginalUndo pair))) (ownedValues (peerUndoTable pair))}
                (justInjective (trans (sym actualR) readR)) runR))
