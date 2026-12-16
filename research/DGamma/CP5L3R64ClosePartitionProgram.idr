module DGamma.CP5L3R64ClosePartitionProgram

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48CheckedForeignLookup
import DGamma.CP5L3R60Unload
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R62EraseForeign
import DGamma.CP5L3R62EraseOwn
import DGamma.CP5L3R64OffProgram
import DGamma.CP5L3R64ProgramRow
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Take exactly the plan's actual close complement. Its own selection
||| is now empty; a foreign selection and observed row are unchanged.
public export
0 l3r64ClosePartitionProgram :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (closing : L3R60Unload whole) -> (actor : name) ->
  {letters, closed, retained, selected, complement : List (L3R61Forward whole)} ->
  L3R61Partition (unloadActor closing) letters closed retained -> L3R61Partition actor letters selected complement ->
  l3r64ProgramRow (unloadNameEq closing) (unloadKeyEq closing) actor selected
    (lookupFiber @{unloadNameEq closing} actor (registry (actionBeforeState (unloadAt closing)))) ->
  (picked : List (L3R61Forward whole) ** rest : List (L3R61Forward whole) **
    (L3R61Partition actor retained picked rest,
     l3r64ProgramRow (unloadNameEq closing) (unloadKeyEq closing) actor picked
       (lookupFiber @{unloadNameEq closing} actor (registry (actionAfterState (unloadAt closing))))))
l3r64ClosePartitionProgram {name} {key} {world} {error} {value} {whole} closing actor {retained} {selected} erased partitioned prior =
  case decEq @{unloadNameEq closing} (unloadActor closing) actor of
    Yes same => ([] ** retained ** replace {p = ownResult} same
      (l3r62EraseOwn erased, snd (l3r64OffProgram (unloadNameEq closing) (unloadKeyEq closing) (unloadActor closing)
        (actionAfterState (unloadAt closing)) [] unloaded) Refl))
    No apart => case l3r62EraseForeign apart erased partitioned of
      (rest ** survives) => (selected ** rest ** (survives,
        replace {p = l3r64ProgramRow (unloadNameEq closing) (unloadKeyEq closing) actor selected}
          (sym (l3r48CheckedForeignLookup (unloadNameEq closing) (unloadKeyEq closing) actor
            (actionBeforeState (unloadAt closing)) (actionAfterState (unloadAt closing)) (LUnload (unloadActor closing))
            LUnloadTag (unloadEquation (unloadNative closing)) (\equal => apart (sym equal)))) prior))
  where
    0 ownResult : name -> Type
    ownResult who = (L3R61Partition who retained [] retained,
      l3r64ProgramRow (unloadNameEq closing) (unloadKeyEq closing) who {whole} []
        (lookupFiber @{unloadNameEq closing} who (registry (actionAfterState (unloadAt closing)))))

    0 unloaded : installedAt @{unloadNameEq closing} (unloadActor closing) (actionAfterState (unloadAt closing)) = False
    unloaded = snd (snd (lUnloadBoundary (unloadNameEq closing) (unloadKeyEq closing) (unloadActor closing)
      (actionBeforeState (unloadAt closing)) (actionAfterState (unloadAt closing)) LUnloadTag
      (checkedActionProjects (unloadNameEq closing) (unloadKeyEq closing) (LUnload (unloadActor closing))
        (actionBeforeState (unloadAt closing)) (actionAfterState (unloadAt closing)) LUnloadTag (unloadEquation (unloadNative closing)))))
