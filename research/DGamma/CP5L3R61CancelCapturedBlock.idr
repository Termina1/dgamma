module DGamma.CP5L3R61CancelCapturedBlock

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5L3R61CapturedBlock
import DGamma.CP5L3R60CloseAtRelated
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R61EraseClosedBlock
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61GroupActor
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R61PartitionUnique
import DGamma.CP5L3R61RecoverCapturedBlock
import DGamma.CP5L3R61Run
import DGamma.CP5L3R61RunUnique
import DGamma.CP5L3R60Unload
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Close on a retained projected prefix whose selected subword is given by
||| the exact native episode block. The close derives its isolated recovery,
||| erases just that block, and reaches the actual post-Unload projection.
||| The producer of the prefix inventory and capture block is separate.
public export
0 l3r61CancelCapturedBlock :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (closing : L3R60Unload whole) -> {letters, selected, complement : List (L3R61Forward whole)} ->
  {current : EffectState name key value world} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} -> {outcome : Maybe error} ->
  (0 empty : bindings (registry first) = []) ->
  AlignedTransitions name key world error value (unloadNameEq closing) (unloadKeyEq closing) whole ->
  TraceIndependent name key world error value (unloadKeyEq closing) whole ->
  L3R61Run whole letters (projectEffectState @{unloadNameEq closing} first) current ->
  EffectStateRelated (unloadKeyEq closing) current
    (projectEffectState @{unloadNameEq closing} (actionBeforeState (unloadAt closing))) ->
  L3R61Partition (unloadActor closing) letters selected complement ->
  L3R61CapturedBlock (unloadNameEq closing) (unloadKeyEq closing) (unloadActor closing) whole
    (locatedActionOrdinal (episodeBegin (unloadEpisode closing))) component (actionBeforeState (unloadAt closing))
    (actionAfterState (episodeBegin (unloadEpisode closing))) (\input => input) undo selected ->
  (0 found : lookupFiber @{unloadNameEq closing} (unloadActor closing) (registry (actionBeforeState (unloadAt closing))) =
    Just (MkFiber component parent bit table (Unloading undo view outcome))) ->
  (image : EffectState name key value world **
    (L3R61Run whole complement (projectEffectState @{unloadNameEq closing} first) image,
     EffectStateRelated (unloadKeyEq closing) image
       (projectEffectState @{unloadNameEq closing} (actionAfterState (unloadAt closing)))))
l3r61CancelCapturedBlock closing empty aligned independent retained actualFrame inventory captured found =
  case l3r61GroupActor (unloadNameEq closing) (unloadKeyEq closing) independent (unloadActor closing) retained of
    (groupedOwn ** groupedOther ** cut ** grouped ** (split, ownRun, otherRun, groupedFrame)) =>
      case l3r61PartitionUnique split inventory of
        (Refl, Refl) =>
          case l3r60CloseAtRelated (unloadKeyEq closing) closing grouped
              (transitive (EffectStateEquivalence (unloadKeyEq closing)) groupedFrame actualFrame) of
            (closed ** (closeRan, closeFrame)) =>
              case l3r61RecoverCapturedBlock closing empty aligned independent captured found of
                (isolated ** recovered ** (isolatedRun, isolatedRan, recoveredOrigin)) =>
                  case l3r61RunUnique isolatedRun ownRun of
                    Refl => case l3r61EraseClosedBlock (unloadKeyEq closing) independent closing split
                                    ownRun otherRun closeRan isolatedRan recoveredOrigin of
                      (image ** (replayed, finalFrame)) => (image ** (replayed,
                        transitive (EffectStateEquivalence (unloadKeyEq closing)) finalFrame closeFrame))
