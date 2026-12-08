module DGamma.L2R27ImmutableLifetime

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.L2R23CandidateWord
import DGamma.L2R23ChainWord
import DGamma.L2R6Iteration
import DGamma.L2R23SelectedPhase
import DGamma.L2R24Lifetime
import DGamma.L2R24PhysicalRelease
import DGamma.L2R26WordBirth
import DGamma.L2R26RawCandidate
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Only a rebirth of the selected name is forbidden by this label test.
||| The evidence is not a resolved lookup, writer dictionary or end state.
public export
NoSameNameBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  name -> Action name key value world error -> Type
NoSameNameBirth subject (OInsert actor parent component) = Not (subject = actor)
NoSameNameBirth subject _ = ()

||| A successful native update preserves conditional immutable metadata.
||| If an own removal does happen, the implication is vacuous thereafter;
||| an eventual checked Remove with no intervening rebirth rules that out.
export
0 nativePreservesObservedDeclaration : {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  (reader : DecEq name) -> (subject : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  (edge : Transition before afterState) -> (0 noBirth : NoSameNameBirth subject (transitionAction edge)) ->
  (0 old : (fiber : Fiber name key value world error) ->
    lookupFiber @{reader} subject (registry before) = Just fiber ->
    (fiberParent fiber, fiberComponent fiber) = (parent, component)) ->
  (fiber : Fiber name key value world error) -> (0 found : lookupFiber @{reader} subject (registry afterState) = Just fiber) ->
  (fiberParent fiber, fiberComponent fiber) = (parent, component)
nativePreservesObservedDeclaration {name} {key} {world} {error} {value} {before} {afterState}
  reader subject parent component (Fired writer ke action tag checked) noBirth old fiber found =
    rawImmutableMetadataUpdate name key world error value writer
      (\selected, metadata => selected = subject -> metadata = (parent, component))
      (actionOwner action) (registry before) (registry afterState)
      (systemRegistryUpdate (applyActionLocalUpdate writer ke action before afterState tag raw))
      (\next, absent, targetEq, subjectEq =>
        case rawAbsentOwnerInsertion name key world error value writer ke action before afterState tag raw absent of
          (bornParent ** bornComponent ** inserted) => void (cannotBirth (actionOwner action) bornParent bornComponent inserted subjectEq noBirth))
      (\selected, previous, present, subjectEq => case subjectEq of
        Refl => old previous (trans (lookupFiberDecEqCoherent reader writer subject (registry before)) present))
      subject fiber (trans (lookupFiberDecEqCoherent writer reader subject (registry afterState)) found) Refl
  where
    0 raw : applyAction @{writer} @{ke} action before = Just (tag, afterState)
    raw = checkedActionProjects writer ke action before afterState tag checked
    0 cannotBirth : (owner : name) -> (p : Parent name) -> (comp : Component key value world error) ->
      (0 isBirth : action = OInsert owner p comp) -> (0 same : owner = subject) ->
      (0 excluded : NoSameNameBirth subject action) -> Void
    cannotBirth owner p comp isBirth same excluded =
      (replace {p = NoSameNameBirth subject} isBirth excluded) (sym same)
