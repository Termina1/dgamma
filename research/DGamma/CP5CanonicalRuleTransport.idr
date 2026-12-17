module DGamma.CP5CanonicalRuleTransport

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5CanonicalNameTransport
import DGamma.CP5CanonicalStableRenaming
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total

||| Only the action constructors admitted by the closing-free cursor check.
||| Advance still runs the actual iterator (and may fail or divert).
public export
data ClosingAction : Action name key value world error -> Type where
  ClosingInsert : ClosingAction (OInsert owner parent component)
  ClosingRetire : ClosingAction (ORetire owner)
  ClosingRemove : ClosingAction (ORemove owner)
  ClosingBegin : ClosingAction (LBegin owner)
  ClosingAdvance : ClosingAction (LAdvance owner)

public export
0 FiringImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  NameBijection name -> (left, right : Maybe (RuleTag, SystemState name key value world error)) -> Type
FiringImage move Nothing Nothing = Unit
FiringImage move (Just (tagL, left)) (Just (tagR, right)) = (tagL = tagR, StateImage move left right)
FiringImage _ _ _ = Void

private
0 rawInsertImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (move : NameBijection name) -> (owner : name) -> (parent : Parent name) ->
  (component : Component key value world error) -> (ambient : world) ->
  (left, right : Registry name key value world error) -> RegistryImage {name} {key} {world} {error} {value} move left right ->
  FiringImage {name} {key} {world} {error} {value} move
    (applyAction @{ne} @{ke} (OInsert owner parent component) (MkSystemState ambient left))
    (applyAction @{ne} @{ke} (OInsert (renameForward move owner) (transportParent move parent) component) (MkSystemState ambient right))
rawInsertImage {name} {key} {world} {error} {value} ne ke move owner parent component ambient left right rows
    with (parentPresent {key} {value} {world} {error} @{ne} parent left &&
      provisionsDisjointFrom {value} {world} {error} @{ke} (componentProvisions component) (bindings left)) proof allowed
  rawInsertImage ne ke move owner parent component ambient left right rows | False =
    rewrite parentPresentImage {name} {key} {world} {error} {value} ne move parent left right rows in
    rewrite disjoint in rewrite allowed in ()
    where
      0 disjoint : provisionsDisjointFrom {value} {world} {error} @{ke} (componentProvisions component) (bindings right) =
        provisionsDisjointFrom {value} {world} {error} @{ke} (componentProvisions component) (bindings left)
      disjoint = trans (cong (provisionsDisjointFrom {value} {world} {error} @{ke} (componentProvisions component)) rows)
        (providesDisjointImage {name} {key} {world} {error} {value} ke move (componentProvisions component) (bindings left))
  rawInsertImage ne ke move owner parent component ambient left right rows | True
      with (lookupFiber {key} {value} {world} {error} @{ne} owner left) proof found
    rawInsertImage ne ke move owner parent component ambient left right rows | True | Nothing =
      rewrite parentPresentImage {name} {key} {world} {error} {value} ne move parent left right rows in
      rewrite disjoint in rewrite allowed in
      rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in
      case left of
        MkCoeffectContext entries _ => case right of
          MkCoeffectContext other _ => (Refl, Refl, cong (Bind (renameForward move owner) (freshFiber component (transportParent move parent)) ::) rows)
      where
        0 disjoint : provisionsDisjointFrom {value} {world} {error} @{ke} (componentProvisions component) (bindings right) =
          provisionsDisjointFrom {value} {world} {error} @{ke} (componentProvisions component) (bindings left)
        disjoint = trans (cong (provisionsDisjointFrom {value} {world} {error} @{ke} (componentProvisions component)) rows)
          (providesDisjointImage {name} {key} {world} {error} {value} ke move (componentProvisions component) (bindings left))
    rawInsertImage ne ke move owner parent component ambient left right rows | True | Just fiber =
      rewrite parentPresentImage {name} {key} {world} {error} {value} ne move parent left right rows in
      rewrite disjoint in rewrite allowed in
      rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in ()
      where
        0 disjoint : provisionsDisjointFrom {value} {world} {error} @{ke} (componentProvisions component) (bindings right) =
          provisionsDisjointFrom {value} {world} {error} @{ke} (componentProvisions component) (bindings left)
        disjoint = trans (cong (provisionsDisjointFrom {value} {world} {error} @{ke} (componentProvisions component)) rows)
          (providesDisjointImage {name} {key} {world} {error} {value} ke move (componentProvisions component) (bindings left))

private
0 rawRetireImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (move : NameBijection name) -> (owner : name) -> (ambient : world) ->
  (left, right : Registry name key value world error) -> RegistryImage {name} {key} {world} {error} {value} move left right ->
  FiringImage {name} {key} {world} {error} {value} move
    (applyAction @{ne} @{ke} (ORetire owner) (MkSystemState ambient left))
    (applyAction @{ne} @{ke} (ORetire (renameForward move owner)) (MkSystemState ambient right))
rawRetireImage {name} {key} {world} {error} {value} ne ke move owner ambient left right rows
    with (lookupFiber {key} {value} {world} {error} @{ne} owner left) proof found
  rawRetireImage ne ke move owner ambient left right rows | Nothing =
    rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in ()
  rawRetireImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table life) =
    rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in
    (Refl, Refl, imageReplace {name} {key} {world} {error} {value} ne move owner (MkFiber component parent True table life) left right rows)

private
0 rawRemoveImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (move : NameBijection name) -> (owner : name) -> (ambient : world) ->
  (left, right : Registry name key value world error) -> RegistryImage {name} {key} {world} {error} {value} move left right ->
  FiringImage {name} {key} {world} {error} {value} move
    (applyAction @{ne} @{ke} (ORemove owner) (MkSystemState ambient left))
    (applyAction @{ne} @{ke} (ORemove (renameForward move owner)) (MkSystemState ambient right))
rawRemoveImage {name} {key} {world} {error} {value} ne ke move owner ambient left right rows
    with (lookupFiber {key} {value} {world} {error} @{ne} owner left) proof found
  rawRemoveImage ne ke move owner ambient left right rows | Nothing =
    rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in ()
  rawRemoveImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table life)
      with (bit && isInactive life && not (hasChild {key} {value} {world} {error} @{ne} owner left)) proof allowed
    rawRemoveImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table life) | False =
      rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in
      rewrite inactiveImage move life in rewrite hasChildImage {name} {key} {world} {error} {value} ne move owner left right rows in
      rewrite allowed in ()
    rawRemoveImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table life) | True =
      rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in
      rewrite inactiveImage move life in rewrite hasChildImage {name} {key} {world} {error} {value} ne move owner left right rows in
      rewrite allowed in (Refl, Refl, imageDelete {name} {key} {world} {error} {value} ne move owner left right rows)

private
0 rawBeginImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (move : NameBijection name) -> (owner : name) -> (ambient : world) ->
  (left, right : Registry name key value world error) -> RegistryImage {name} {key} {world} {error} {value} move left right ->
  FiringImage {name} {key} {world} {error} {value} move
    (applyAction @{ne} @{ke} (LBegin owner) (MkSystemState ambient left))
    (applyAction @{ne} @{ke} (LBegin (renameForward move owner)) (MkSystemState ambient right))
rawBeginImage {name} {key} {world} {error} {value} ne ke move owner ambient left right rows
    with (lookupFiber {key} {value} {world} {error} @{ne} owner left) proof found
  rawBeginImage ne ke move owner ambient left right rows | Nothing =
    rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in ()
  rawBeginImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table (Inactive (Just outcome))) =
    rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in ()
  rawBeginImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table (Reloading rest undo view)) =
    rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in ()
  rawBeginImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table (Active undo view)) =
    rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in ()
  rawBeginImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table (Unloading undo view outcome)) =
    rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in ()
  rawBeginImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table (Inactive Nothing))
      with (targetFiber @{ne} @{ke} (MkFiber component parent bit table (Inactive Nothing)) left) proof resolved
    rawBeginImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table (Inactive Nothing)) | Nothing =
      rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in
      rewrite targetImage {name} {key} {world} {error} {value} ne ke move component parent bit table (Inactive Nothing) left right rows in
      rewrite resolved in ()
    rawBeginImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table (Inactive Nothing)) | Just view =
      rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in
      rewrite targetImage {name} {key} {world} {error} {value} ne ke move component parent bit table (Inactive Nothing) left right rows in
      rewrite resolved in (Refl, Refl, imageReplace {name} {key} {world} {error} {value} ne move owner
        (MkFiber component parent bit table (Reloading (componentProgram component) id view)) left right rows)

private
0 matchesImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (move : NameBijection name) ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (life : Lifecycle key value world error name (dependencies (componentDependencies component)) (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (left, right : Registry name key value world error) -> RegistryImage {name} {key} {world} {error} {value} move left right ->
  targetMatches @{ne} (targetFiber @{ne} @{ke} (transportFiber move (MkFiber component parent bit table life)) right) (transportView move view) =
  targetMatches @{ne} (targetFiber @{ne} @{ke} (MkFiber component parent bit table life) left) view
matchesImage {name} {key} {world} {error} {value} ne ke move component parent bit table life view left right rows =
  trans (cong (\target => targetMatches @{ne} target (transportView move view))
    (targetImage {name} {key} {world} {error} {value} ne ke move component parent bit table life left right rows))
    (targetMatchesImage ne move view (targetFiber @{ne} @{ke} (MkFiber component parent bit table life) left))

private
0 rawAdvanceImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (move : NameBijection name) -> (owner : name) -> (ambient : world) ->
  (left, right : Registry name key value world error) -> RegistryImage {name} {key} {world} {error} {value} move left right ->
  FiringImage {name} {key} {world} {error} {value} move
    (applyAction @{ne} @{ke} (LAdvance owner) (MkSystemState ambient left))
    (applyAction @{ne} @{ke} (LAdvance (renameForward move owner)) (MkSystemState ambient right))
rawAdvanceImage {name} {key} {world} {error} {value} ne ke move owner ambient left right rows
    with (lookupFiber {key} {value} {world} {error} @{ne} owner left) proof found
  rawAdvanceImage ne ke move owner ambient left right rows | Nothing =
    rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in ()
  rawAdvanceImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table (Inactive outcome)) =
    rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in ()
  rawAdvanceImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table (Active undo view)) =
    rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in ()
  rawAdvanceImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table (Unloading undo view outcome)) =
    rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in ()
  rawAdvanceImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table (Reloading [] undo view))
      with (targetMatches @{ne} (targetFiber @{ne} @{ke} (MkFiber component parent bit table (Reloading [] undo view)) left) view) proof matches
    rawAdvanceImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table (Reloading [] undo view)) | True =
      rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in
      rewrite matchesImage {name} {key} {world} {error} {value} ne ke move component parent bit table (Reloading [] undo view) view left right rows in rewrite matches in (Refl, Refl, imageReplace {name} {key} {world} {error} {value} ne move owner
        (MkFiber component parent bit table (Active undo view)) left right rows)
    rawAdvanceImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table (Reloading [] undo view)) | False =
      rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in
      rewrite matchesImage {name} {key} {world} {error} {value} ne ke move component parent bit table (Reloading [] undo view) view left right rows in rewrite matches in (Refl, Refl, imageReplace {name} {key} {world} {error} {value} ne move owner
        (MkFiber component parent bit table (Unloading undo view Nothing)) left right rows)
  rawAdvanceImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table (Reloading (stage :: rest) undo view))
      with (resolveCommittedValues {value} {world} {error} @{ne} @{ke} (dependencies (componentDependencies component)) view left) proof received
    rawAdvanceImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table (Reloading (stage :: rest) undo view)) | Nothing =
      rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in
      rewrite committedValuesImage {name} {key} {world} {error} {value} ne ke move (dependencies (componentDependencies component)) view left right rows in rewrite received in ()
    rawAdvanceImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table (Reloading (stage :: rest) undo view)) | Just capability
        with (runStepEffect stage capability
          (MkLocalState ambient (restrictOwnedPreservingOrder @{ke} (componentProvisions component) (ownedValues table)))) proof yielded
      rawAdvanceImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table (Reloading (stage :: rest) undo view)) | Just capability | Left failure =
        rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in
        rewrite committedValuesImage {name} {key} {world} {error} {value} ne ke move (dependencies (componentDependencies component)) view left right rows in rewrite received in rewrite yielded in
        (Refl, Refl, imageReplace {name} {key} {world} {error} {value} ne move owner
          (MkFiber component parent bit table (Unloading undo view (Just failure))) left right rows)
      rawAdvanceImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table (Reloading (stage :: rest) undo view)) | Just capability | Right (localAfter, inverse)
          with (targetMatches @{ne} (targetFiber @{ne} @{ke} (MkFiber component parent bit table (Reloading (stage :: rest) undo view)) left) view) proof matches
        rawAdvanceImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table (Reloading (stage :: rest) undo view)) | Just capability | Right (localAfter, inverse) | False =
          rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in
          rewrite committedValuesImage {name} {key} {world} {error} {value} ne ke move (dependencies (componentDependencies component)) view left right rows in rewrite received in rewrite yielded in
          rewrite matchesImage {name} {key} {world} {error} {value} ne ke move component parent bit table (Reloading (stage :: rest) undo view) view left right rows in rewrite matches in (Refl, Refl, imageReplace {name} {key} {world} {error} {value} ne move owner
            (MkFiber component parent bit (localTable localAfter) (Unloading (pushLocalUndo @{ke} (componentProvisions component) undo inverse) view Nothing)) left right rows)
        rawAdvanceImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table (Reloading (stage :: []) undo view)) | Just capability | Right (localAfter, inverse) | True =
          rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in
          rewrite committedValuesImage {name} {key} {world} {error} {value} ne ke move (dependencies (componentDependencies component)) view left right rows in rewrite received in rewrite yielded in
          rewrite matchesImage {name} {key} {world} {error} {value} ne ke move component parent bit table (Reloading (stage :: []) undo view) view left right rows in rewrite matches in (Refl, Refl, imageReplace {name} {key} {world} {error} {value} ne move owner
            (MkFiber component parent bit (localTable localAfter) (Active (pushLocalUndo @{ke} (componentProvisions component) undo inverse) view)) left right rows)
        rawAdvanceImage ne ke move owner ambient left right rows | Just (MkFiber component parent bit table (Reloading (stage :: (next :: more)) undo view)) | Just capability | Right (localAfter, inverse) | True =
          rewrite trans (lookupImage {name} {key} {world} {error} {value} ne move owner left right rows) (cong (map (transportFiber move)) found) in
          rewrite committedValuesImage {name} {key} {world} {error} {value} ne ke move (dependencies (componentDependencies component)) view left right rows in rewrite received in rewrite yielded in
          rewrite matchesImage {name} {key} {world} {error} {value} ne ke move component parent bit table (Reloading (stage :: (next :: more)) undo view) view left right rows in rewrite matches in (Refl, Refl, imageReplace {name} {key} {world} {error} {value} ne move owner
            (MkFiber component parent bit (localTable localAfter) (Reloading (next :: more) (pushLocalUndo @{ke} (componentProvisions component) undo inverse) view)) left right rows)

export
0 rawClosingImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (move : NameBijection name) ->
  (action : Action name key value world error) -> ClosingAction action ->
  (left, right : SystemState name key value world error) -> StateImage move left right ->
  FiringImage {name} {key} {world} {error} {value} move (applyAction @{ne} @{ke} action left)
    (applyAction @{ne} @{ke} (renamedGuardAction move action) right)
rawClosingImage ne ke move (OInsert owner Root component) ClosingInsert (MkSystemState ambient left) (MkSystemState other right) (ambientSame, rows) =
  case ambientSame of Refl => rawInsertImage ne ke move owner Root component ambient left right rows
rawClosingImage ne ke move (OInsert owner (ChildOf parent) component) ClosingInsert (MkSystemState ambient left) (MkSystemState other right) (ambientSame, rows) =
  case ambientSame of Refl => rawInsertImage ne ke move owner (ChildOf parent) component ambient left right rows
rawClosingImage ne ke move (ORetire owner) ClosingRetire (MkSystemState ambient left) (MkSystemState other right) (ambientSame, rows) =
  case ambientSame of Refl => rawRetireImage ne ke move owner ambient left right rows
rawClosingImage ne ke move (ORemove owner) ClosingRemove (MkSystemState ambient left) (MkSystemState other right) (ambientSame, rows) =
  case ambientSame of Refl => rawRemoveImage ne ke move owner ambient left right rows
rawClosingImage ne ke move (LBegin owner) ClosingBegin (MkSystemState ambient left) (MkSystemState other right) (ambientSame, rows) =
  case ambientSame of Refl => rawBeginImage ne ke move owner ambient left right rows
rawClosingImage ne ke move (LAdvance owner) ClosingAdvance (MkSystemState ambient left) (MkSystemState other right) (ambientSame, rows) =
  case ambientSame of Refl => rawAdvanceImage ne ke move owner ambient left right rows

||| Produce the actual checked target edge, preserving its precise rule tag.
||| Theorem 59 validates the raw right step at its well-formed source cut.
export
0 checkedClosingImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (move : NameBijection name) ->
  (action : Action name key value world error) -> ClosingAction action ->
  (left, right, next : SystemState name key value world error) -> (tag : RuleTag) -> StateImage move left right ->
  registryWellFormed @{ne} @{ke} right = True -> checkedApplyAction @{ne} @{ke} action left = Just (tag, next) ->
  (target : SystemState name key value world error **
    (checkedApplyAction @{ne} @{ke} (renamedGuardAction move action) right = Just (tag, target),
     StateImage move next target, registryWellFormed @{ne} @{ke} target = True))
checkedClosingImage {name} {key} {world} {error} {value} ne ke move action closing left right next tag image valid checked =
  inspect (applyAction @{ne} @{ke} (renamedGuardAction move action) right) Refl
    (rewrite sym (checkedActionProjects ne ke action left next tag checked) in rawClosingImage ne ke move action closing left right image)
  where
    0 inspect : (seen : Maybe (RuleTag, SystemState name key value world error)) ->
      applyAction @{ne} @{ke} (renamedGuardAction move action) right = seen ->
      FiringImage {name} {key} {world} {error} {value} move (Just (tag, next)) seen ->
      (target : SystemState name key value world error **
        (checkedApplyAction @{ne} @{ke} (renamedGuardAction move action) right = Just (tag, target),
         StateImage move next target, registryWellFormed @{ne} @{ke} target = True))
    inspect Nothing _ rejected = void rejected
    inspect (Just (seenTag, target)) raw (tagSame, imageNext) = case tagSame of
      Refl => seal (preservationTheoremProof ne ke (renamedGuardAction move action) right target tag valid raw)
        (\good => rewrite raw in rewrite good in Refl)
      where
        0 seal : registryWellFormed @{ne} @{ke} target = True ->
          ((0 good : registryWellFormed @{ne} @{ke} target = True) ->
            checkedApplyAction @{ne} @{ke} (renamedGuardAction move action) right = Just (tag, target)) ->
          (out : SystemState name key value world error **
            (checkedApplyAction @{ne} @{ke} (renamedGuardAction move action) right = Just (tag, out),
             StateImage move next out, registryWellFormed @{ne} @{ke} out = True))
        seal validTarget fires = (target ** (fires validTarget, imageNext, validTarget))
