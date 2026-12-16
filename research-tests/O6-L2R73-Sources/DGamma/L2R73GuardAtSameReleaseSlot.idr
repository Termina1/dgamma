module DGamma.L2R73GuardAtSameReleaseSlot

import Builtin
import Prelude.Types
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R3Attached
import DGamma.L2R6ForcedScan
import DGamma.L2R69LocatedActionAtSameSlot
import DGamma.L2R73SourceAtSameSlot
import DGamma.L2R73GuardFromNativeRelease
import Decidable.Equality

%default total
%unbound_implicits off

||| Transfer the native guard only after deriving BOTH the same physical
||| source and the same complete action at the slot on the same tape.
||| There is no equality hypothesis on component functions or states.
export
0 guardAtSameReleaseSlot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (comp : Component key value world error) ->
  (release : DGamma.L2R3Attached.AttachedRelease name key world error value ne actor run comp) ->
  (label : Action name key value world error) -> (query : LocatedActionOccurrence label run) ->
  (0 same : locatedActionOrdinal query = locatedActionOrdinal (releaseOccurrence release)) ->
  ownChildReleaseStep ne ke comp (actionBeforeState query) label = True
guardAtSameReleaseSlot ne ke actor comp release label query same =
  rewrite sourceAtSameSlot (releaseOccurrence release) query same in
  rewrite locatedActionAtSameSlot (releaseOccurrence release) query same in
    guardFromNativeRelease ne ke actor comp release
