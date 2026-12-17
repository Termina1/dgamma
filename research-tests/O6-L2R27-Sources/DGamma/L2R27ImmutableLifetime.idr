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

||| An arbitrary nonempty *or empty* native prefix may precede the observed
||| birth. An arbitrary interval of checked steps follows it. All that is
||| needed in that interval is no new birth for this name and final presence.
export
0 immutableAfterLabelBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (reader : DecEq name) -> (subject : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  (pre, middle : List (Action name key value world error)) ->
  {labels : List (Action name key value world error)} -> (spine : NativeLabelSpine run labels) ->
  (0 exact : labels = pre ++ OInsert subject parent component :: middle) ->
  (0 safe : All (NoSameNameBirth subject) middle) ->
  (fiber : Fiber name key value world error) ->
  (0 found : lookupFiber @{reader} subject (registry last) = Just fiber) ->
  (fiberParent fiber, fiberComponent fiber) = (parent, component)
immutableAfterLabelBirth reader subject parent component [] middle (ReadNothing state) exact safe fiber found = absurd exact
immutableAfterLabelBirth reader subject parent component (_ :: pre) middle (ReadNothing state) exact safe fiber found = absurd exact
immutableAfterLabelBirth {name} {key} {world} {error} {value} reader subject parent component [] middle (ReadOne {mid} _ edge label later) exact safe fiber found =
  case consInjective exact of
    (birth, remaining) => carry later (replace {p = All (NoSameNameBirth subject)} (sym remaining) safe)
      (\seen, present => justInjective (trans (sym (cong declarationView present))
        (declarationAtNativeBirth reader subject parent component edge (trans label birth)))) fiber found
  where
    0 carry : {source, end : SystemState name key value world error} -> {tail : Transitions source end} ->
      {word : List (Action name key value world error)} -> NativeLabelSpine tail word -> (0 safe : All (NoSameNameBirth subject) word) ->
      (0 previous : (seen : Fiber name key value world error) -> lookupFiber @{reader} subject (registry source) = Just seen ->
        (fiberParent seen, fiberComponent seen) = (parent, component)) ->
      (seen : Fiber name key value world error) -> (0 present : lookupFiber @{reader} subject (registry end) = Just seen) ->
      (fiberParent seen, fiberComponent seen) = (parent, component)
    carry (ReadNothing _) [] previous seen present = previous seen present
    carry (ReadOne _ step actual rest) (allowed :: remaining) previous seen present = carry rest remaining
      (\next, observed => nativePreservesObservedDeclaration reader subject parent component step
        (replace {p = NoSameNameBirth subject} (sym actual) allowed) previous next observed) seen present
immutableAfterLabelBirth reader subject parent component (_ :: pre) middle (ReadOne _ edge label later) exact safe fiber found =
  immutableAfterLabelBirth reader subject parent component pre middle later (snd (consInjective exact)) safe fiber found

||| A checked Remove must really find its source fiber; coherence applies
||| to lawful lookups, not to the dictionary values as a whole.
export
0 observedCheckedRemoveBinding : {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} -> (reader : DecEq name) -> (subject : name) ->
  (edge : Transition before afterState) -> (0 remove : transitionAction edge = ORemove subject) ->
  (fiber : Fiber name key value world error ** lookupFiber @{reader} subject (registry before) = Just fiber)
observedCheckedRemoveBinding {before = MkSystemState ambient source} {afterState} reader subject (Fired writer ke action tag checked) remove =
  case remove of
    Refl => case removeSuccessView writer ke subject ambient source tag afterState
      (checkedActionProjects writer ke (ORemove subject) (MkSystemState ambient source) afterState tag checked) of
      MkRemoveSuccessView fiber found guard noChild =>
        (fiber ** trans (lookupFiberDecEqCoherent reader writer subject source) found)

||| Only the authentic Remove's OWN prefix is examined. `pre` can hold
||| any earlier native actions; `middle` follows the observed birth, and
||| nothing is assumed about the native suffix AFTER the checked Remove.
export
0 immutableAtLocatedRemove : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {run : Transitions initial final} ->
  (reader : DecEq name) -> (subject : name) -> (parent : Parent name) -> (comp : Component key value world error) ->
  (release : LocatedActionOccurrence (ORemove subject) run) ->
  (pre, middle : List (Action name key value world error)) ->
  (0 beforeLabels : chainWord (beforeActionOccurrence release) = pre ++ OInsert subject parent comp :: middle) ->
  (0 safe : All (NoSameNameBirth subject) middle) ->
  declarationAt reader subject (actionBeforeState release) = Just (parent, comp)
immutableAtLocatedRemove reader subject parent comp release pre middle beforeLabels safe =
  case observedCheckedRemoveBinding reader subject (locatedTransition release) (locatedAction release) of
    (fiber ** found) => trans (cong declarationView found) (cong Just
      (immutableAfterLabelBirth reader subject parent comp pre middle (readExactChain (beforeActionOccurrence release))
        beforeLabels safe fiber found))

||| Both occurrences are read from this candidate, not matched to another
||| registry. Only the exact labels BEFORE its actual Remove are constrained
||| by the interval shape; the suffix after the Remove is unrestricted.
export
0 independentlyObservedRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {run : Transitions initial final} ->
  (ne : DecEq name) -> (child, parent : name) -> (comp : Component key value world error) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (labels : List (Action name key value world error)) -> (0 exact : nativeActionWord trail = labels) ->
  (pre, middle : List (Action name key value world error)) -> (releaseAt : Nat) ->
  (0 readsBirth : head' (drop (length pre) labels) = Just (OInsert child (ChildOf parent) comp)) ->
  (0 readsRelease : head' (drop releaseAt labels) = Just (ORemove child)) ->
  (0 prefixShape : take releaseAt labels = pre ++ OInsert child (ChildOf parent) comp :: middle) ->
  (0 safe : All (NoSameNameBirth child) middle) ->
  RawBirthRelease name key world error value ne child parent comp run (length pre) releaseAt
independentlyObservedRelease {run} ne child parent comp trail labels exact pre middle releaseAt readsBirth readsRelease prefixShape safe =
  case locateFromExactWord trail labels exact (length pre) (OInsert child (ChildOf parent) comp) readsBirth of
    (birth ** birthSlot) => case locateFromExactWord trail labels exact releaseAt (ORemove child) readsRelease of
      (release ** releaseSlot) => MkRawBirthRelease birth release birthSlot releaseSlot
        (immutableAtLocatedRemove ne child (ChildOf parent) comp release pre middle
          (trans (physicalPrefixLabels release)
            (trans (cong (\slot => take slot (chainWord run)) releaseSlot)
              (trans (cong (take releaseAt) (trans (sym (trailChainWord trail)) exact)) prefixShape))) safe)
