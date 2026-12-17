module DGamma.CP5L3R53OriginalOwnTableRun

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R52OpenedAligned
import DGamma.CP5L3R53InstalledCutCapability
import DGamma.CP5L3R53OwnTableRun
import DGamma.CP5L3R53ReadOwnTableRun
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the actor's actual forward own computation from its Begin seed
||| to its Active endpoint table. Every stage uses the endpoint's real
||| committed vector, witnessed at that original stage's physical origin.
public export
0 l3r53OriginalOwnTableRun :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  (body : L3R48OriginalUndo nameEq keyEq actor tape component parent bit table undo view) ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  registryWellFormed @{nameEq} @{keyEq} first = True ->
  (capability : DepValues key value (dependencies (componentDependencies component)) **
    ( resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        (dependencies (componentDependencies component)) view (registry last) = Just capability,
      L3R53OwnTableRun keyEq component capability (componentProgram component)
        (ownedValues (nativeSeedTable body)) (ownedValues table) ))
l3r53OriginalOwnTableRun {nameEq} {keyEq} {component} {parent} {bit} {table} {undo} {view} body aligned valid =
  case l3r52OpenedAligned nameEq keyEq (nativeOpening body) aligned valid of
    (suffixAligned, _) =>
      case l3r53InstalledCutCapability body aligned valid NoTransitions (traceAfterLastOpening (nativeOpening body)) Refl of
        (capability ** (_, endpoint)) => (capability ** (endpoint,
          l3r53ReadOwnTableRun (originalUndoSpine body) suffixAligned
            (MkFiber component parent False (nativeSeedTable body) (Reloading (componentProgram component) id view))
            (MkFiber component parent bit table (Active undo view))
            (nativeOpeningLookup body) (originalUndoLookup body) capability (\prior, following, split =>
              case l3r53InstalledCutCapability body aligned valid prior following split of
                (_ ** (actualCut, actualEnd)) => trans actualCut (trans (sym actualEnd) endpoint))))
