module DGamma.L2R21Grammar

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R3Attached
import DGamma.L2R3AttachedGap
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The lane's owned lifecycle core embeds without moving a single native edge.
public export
0 productionCore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {core : Transitions first last} ->
  {nameEq : DecEq name} -> {actor : name} ->
  ActorLifecycleOnlyExtended nameEq actor core -> ActorLifecycleCore nameEq actor core
productionCore ExtendedLifecycleEnd = CoreLifecycleEnd
productionCore (ExtendedLifecycleStep step rest life owner later) =
  CoreLifecycleStep step rest life owner (productionCore later)
productionCore (ExtendedYieldedRegistrationStep step rest actual later) =
  CoreYieldedRegistrationStep step rest actual (productionCore later)
productionCore (ExtendedChildRetireStep step rest child fiber found parent actual later) =
  CoreChildRetireStep step rest child fiber found parent actual (productionCore later)
productionCore (ExtendedChildRemoveStep step rest child fiber found parent actual later) =
  CoreChildRemoveStep step rest child fiber found parent actual (productionCore later)

||| Preserve the located release edge and the exact installed child payload.
public export
0 productionRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {core : Transitions first last} ->
  {nameEq : DecEq name} -> {actor : name} -> {component : Component key value world error} ->
  DGamma.L2R3Attached.AttachedRelease name key world error value nameEq actor core component ->
  DGamma.CP3.AttachedRelease name key world error value nameEq actor core component
productionRelease (DGamma.L2R3Attached.MkAttachedRelease child fiber removal found parent shared childKey rootKey) =
  DGamma.CP3.MkAttachedRelease child fiber removal found parent shared childKey rootKey

||| Birth-only ordered bundles embed in production with the same history.
||| There is no unrestricted reverse conversion: production also admits
||| checked Retire and Remove for already bundled roots.
public export
0 productionOrderedBirths : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, start, last : SystemState name key value world error} ->
  {core : Transitions first cut} -> {bundle : Transitions start last} ->
  {nameEq : DecEq name} -> {actor : name} -> {history : List name} ->
  DGamma.L2R3Attached.OrderedForcedRootBundle nameEq actor core history bundle ->
  DGamma.CP3.OrderedForcedRootBundle nameEq actor core history bundle
productionOrderedBirths DGamma.L2R3Attached.ForcedBundleEnd = DGamma.CP3.ForcedBundleEnd
productionOrderedBirths (DGamma.L2R3Attached.ForcedBundleStep root component step rest actual reason tail) =
  DGamma.CP3.ForcedBundleInsert root component step rest actual (translate reason) (productionOrderedBirths tail)
  where
    0 translate : DGamma.L2R3Attached.AttachedReason nameEq actor core history component ->
      DGamma.CP3.AttachedReason nameEq actor core history component
    translate (DGamma.L2R3Attached.KeyReleased release) = DGamma.CP3.KeyReleased (productionRelease release)
    translate (DGamma.L2R3Attached.EarlierForcedRoot member) = DGamma.CP3.EarlierForcedRoot member

||| Change only the grammar proof, not the trace, opening or physical split.
public export
0 productionAttachedBody : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {body : Transitions first last} ->
  {nameEq : DecEq name} -> {actor : name} ->
  ActorLifecycleOnlyAttached nameEq actor body -> ActorLifecycleOnly nameEq actor body
productionAttachedBody (AttachedWithoutRoots core owned) = ActorWithoutForcedRoots core (productionCore owned)
productionAttachedBody (AttachedWithRoots core owned bundle ordered) =
  ActorWithForcedRoots core (productionCore owned) bundle (productionOrderedBirths ordered)

||| Frozen located block on precisely the lane occurrence's trace.
||| This is the block grammar, not CanonicalInputPlacement or full sanction.
public export
0 productionAttachedBlock : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  LocatedOpenEpisodeBlockAttached name key world error value nameEq keyEq actor trace ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor trace
productionAttachedBlock (MkLocatedOpenEpisodeBlockAttached pre opened cut before begin core installed grammar after earlier later active split) =
  MkLocatedOpenEpisodeBlock pre opened cut before begin core installed (productionAttachedBody grammar) after earlier later active split

||| The physical occurrence and its two bounds survive the grammar embedding.
public export
0 productionBundleMember : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {action : Action name key value world error} -> {ordinal : Nat} ->
  DGamma.L2R3AttachedGap.AttachedBundleOccurrence name key world error value nameEq keyEq trace action ordinal ->
  DGamma.CP3.AttachedBundleOccurrence name key world error value nameEq keyEq trace action ordinal
productionBundleMember (DGamma.L2R3AttachedGap.MkAttachedBundleOccurrence actor
  (MkLocatedOpenEpisodeBlockAttached pre opened end before begin body installed grammar after earlier later active decomp)
  cut core owned bundle ordered split occurrence offset offsetEq position lower upper) =
  DGamma.CP3.MkAttachedBundleOccurrence actor
    (MkLocatedOpenEpisodeBlock pre opened end before begin body installed (productionAttachedBody grammar) after earlier later active decomp)
    cut core (productionCore owned) bundle (productionOrderedBirths ordered) split occurrence offset offsetEq position lower upper
