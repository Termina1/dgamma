module DGamma.CP5CanonicalProjectedEquivariance

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalNameTransport
import DGamma.CP5CanonicalStableRenaming
import DGamma.CP5CanonicalWordTransport
import Data.List
import Data.Maybe
import Decidable.Equality

%default total

private
0 emptyWellFormed : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (initial : SystemState name key value world error) ->
  bindings (registry initial) = [] -> registryWellFormed @{ne} @{ke} initial = True
emptyWellFormed ne ke initial empty = rewrite empty in Refl

private
0 emptyImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (move : NameBijection name) -> (left, right : SystemState name key value world error) ->
  bindings (registry left) = [] -> bindings (registry right) = [] -> worldState right = worldState left -> StateImage move left right
emptyImage {name} {key} {world} {error} {value} move left right emptyL emptyR ambient =
  (ambient, trans emptyR (sym (cong (map (transportEntry {name} {key} {world} {error} {value} move)) emptyL)))

private
0 positive : (b : Bool) -> b = True -> (ok : b = True ** decEq b True = Yes ok)
positive False Refl impossible
positive True _ = (Refl ** Refl)

private
0 projectedAccepts : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, end : SystemState name key value world error} -> (0 empty : bindings (registry initial) = []) ->
  {actions : List (Action name key value world error)} -> (catalogue : WordCatalogEntries protocol actions) ->
  {trace : Transitions initial end} -> (word : CanonicalWord ne ke actions trace) -> TraceComponentsTotal ne ke trace ->
  quiet @{ne} @{ke} end = True -> noFailedFibers end = True -> cursorWordSafe word = True -> WordTagsApproved protocol word catalogue ->
  projectedNativeCheck ne ke protocol initial empty actions catalogue = True
projectedAccepts ne ke protocol {end} empty catalogue word provisionOK quietOK healthyOK cursorOK tagsOK =
  case checkCanonicalWordAccepts word provisionOK of
    (_ ** nativeExact) => case positive (quiet @{ne} @{ke} end) quietOK of
      (_ ** quietExact) => case positive (noFailedFibers end) healthyOK of
        (_ ** healthExact) => case positive (cursorWordSafe word) cursorOK of
          (_ ** cursorExact) => rewrite nativeExact in rewrite quietExact in rewrite healthExact in rewrite cursorExact in
            checkWordDisciplineAccepts protocol word empty catalogue cursorOK tagsOK

||| One-way acceptance transport uses only the native successful step, totality,
||| endpoint and licence witnesses recovered from the original verifier.
export
0 projectedNativeCheckTransports : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) -> (move : NameBijection name) ->
  (left, right : SystemState name key value world error) -> (0 emptyL : bindings (registry left) = []) ->
  (0 emptyR : bindings (registry right) = []) -> worldState right = worldState left ->
  (actions : List (Action name key value world error)) -> (catalogue : WordCatalogEntries protocol actions) ->
  projectedNativeCheck ne ke protocol left emptyL actions catalogue = True ->
  projectedNativeCheck ne ke protocol right emptyR (map (renamedGuardAction move) actions) (renamedWordCatalogue {protocol} move actions catalogue) = True
projectedNativeCheckTransports ne ke protocol move left right emptyL emptyR ambient actions catalogue accepted
    with (checkCanonicalWord ne ke left actions)
  projectedNativeCheckTransports ne ke protocol move left right emptyL emptyR ambient actions catalogue Refl | Nothing impossible
  projectedNativeCheckTransports ne ke protocol move left right emptyL emptyR ambient actions catalogue accepted | Just native
      with (decEq (quiet @{ne} @{ke} (certifiedFinal (wordExecution native))) True)
    projectedNativeCheckTransports ne ke protocol move left right emptyL emptyR ambient actions catalogue Refl | Just native | No _ impossible
    projectedNativeCheckTransports ne ke protocol move left right emptyL emptyR ambient actions catalogue accepted | Just native | Yes quietEnd
        with (decEq (noFailedFibers (certifiedFinal (wordExecution native))) True)
      projectedNativeCheckTransports ne ke protocol move left right emptyL emptyR ambient actions catalogue Refl | Just native | Yes quietEnd | No _ impossible
      projectedNativeCheckTransports ne ke protocol move left right emptyL emptyR ambient actions catalogue accepted | Just native | Yes quietEnd | Yes healthyEnd
          with (decEq (cursorWordSafe (wordEvidence native)) True)
        projectedNativeCheckTransports ne ke protocol move left right emptyL emptyR ambient actions catalogue Refl | Just native | Yes quietEnd | Yes healthyEnd | No _ impossible
        projectedNativeCheckTransports ne ke protocol move left right emptyL emptyR ambient actions catalogue accepted | Just native | Yes quietEnd | Yes healthyEnd | Yes safe =
          case closingWordImage protocol move right (emptyImage move left right emptyL emptyR ambient) (emptyWellFormed ne ke right emptyR)
            (wordEvidence native) (certifiedTotality (wordExecution native)) safe catalogue
            (checkWordDisciplineApproves protocol (wordEvidence native) emptyL catalogue accepted) of
            (target ** replay ** aligned ** (image, provisionOK, cursorOK, tagsOK)) =>
              projectedAccepts ne ke protocol emptyR (renamedWordCatalogue {protocol} move actions catalogue) aligned provisionOK
                (trans (quietImage ne ke move (certifiedFinal (wordExecution native)) target image) quietEnd)
                (trans (healthyImage move (certifiedFinal (wordExecution native)) target image) healthyEnd) cursorOK tagsOK

private
0 inverseMove : NameBijection name -> NameBijection name
inverseMove move = MkNameBijection (renameBackward move) (renameForward move) (renameRightInverse move) (renameLeftInverse move)

private
0 PackedAction : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  RegistrationProtocol key value world error -> Type
PackedAction {name} {key} {world} {error} {value} protocol =
  (action : Action name key value world error ** ActionCatalogEntries protocol action)

private
0 PackedWord : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  RegistrationProtocol key value world error -> Type
PackedWord {name} {key} {world} {error} {value} protocol =
  (actions : List (Action name key value world error) ** WordCatalogEntries protocol actions)

private
0 renamePackedAction : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> NameBijection name ->
  PackedAction {name} protocol -> PackedAction {name} protocol
renamePackedAction {protocol} move (action ** entries) =
  (renamedGuardAction move action ** renamedActionCatalogue {protocol} move action entries)

private
0 renamePackedWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> NameBijection name ->
  PackedWord {name} protocol -> PackedWord {name} protocol
renamePackedWord {protocol} move (actions ** entries) =
  (map (renamedGuardAction move) actions ** renamedWordCatalogue {protocol} move actions entries)

private
0 packCons : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  PackedAction {name} protocol -> PackedWord {name} protocol -> PackedWord {name} protocol
packCons (action ** permit) (actions ** permits) = (action :: actions ** (permit, permits))

private
0 inverseActionCatalogue : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (move : NameBijection name) ->
  (action : Action name key value world error) -> (entries : ActionCatalogEntries protocol action) ->
  renamePackedAction {protocol} (inverseMove move) (renamePackedAction {protocol} move (action ** entries)) = (action ** entries)
inverseActionCatalogue move (OInsert owner Root component) entries = rewrite renameLeftInverse move owner in Refl
inverseActionCatalogue move (OInsert owner (ChildOf parent) component) entries =
  rewrite renameLeftInverse move owner in rewrite renameLeftInverse move parent in Refl
inverseActionCatalogue move (ORetire owner) entries = rewrite renameLeftInverse move owner in Refl
inverseActionCatalogue move (ORemove owner) entries = rewrite renameLeftInverse move owner in Refl
inverseActionCatalogue move (LBegin owner) entries = rewrite renameLeftInverse move owner in Refl
inverseActionCatalogue move (LAdvance owner) entries = rewrite renameLeftInverse move owner in Refl
inverseActionCatalogue move (LDivert owner) entries = rewrite renameLeftInverse move owner in Refl
inverseActionCatalogue move (LLeave owner) entries = rewrite renameLeftInverse move owner in Refl
inverseActionCatalogue move (LUnload owner) entries = rewrite renameLeftInverse move owner in Refl

private
0 inverseWordCatalogue : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (move : NameBijection name) ->
  (actions : List (Action name key value world error)) -> (entries : WordCatalogEntries protocol actions) ->
  renamePackedWord {protocol} (inverseMove move) (renamePackedWord {protocol} move (actions ** entries)) = (actions ** entries)
inverseWordCatalogue move [] entries = Refl
inverseWordCatalogue {protocol} move (action :: actions) (head, rest) = cong2 (packCons {protocol})
  (inverseActionCatalogue {protocol} move action head) (inverseWordCatalogue {protocol} move actions rest)

private
0 boolExtensional : (x, y : Bool) -> (x = True -> y = True) -> (y = True -> x = True) -> x = y
boolExtensional False False _ _ = Refl
boolExtensional False True _ backward = void (absurd (backward Refl))
boolExtensional True False forward _ = void (absurd (forward Refl))
boolExtensional True True _ _ = Refl

||| Lemma 56 equivariance of the native verifier (without the separate
||| occurrence-chronology predicate). Exact typed catalogue slots are moved
||| with the same bijection, not recomputed by the target candidate.
export
0 projectedNativeCheckEquivariantBetween : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) -> (move : NameBijection name) ->
  (left, right : SystemState name key value world error) -> (0 emptyL : bindings (registry left) = []) ->
  (0 emptyR : bindings (registry right) = []) -> worldState right = worldState left ->
  (actions : List (Action name key value world error)) -> (catalogue : WordCatalogEntries protocol actions) ->
  projectedNativeCheck ne ke protocol left emptyL actions catalogue =
  projectedNativeCheck ne ke protocol right emptyR (map (renamedGuardAction move) actions) (renamedWordCatalogue {protocol} move actions catalogue)
projectedNativeCheckEquivariantBetween {name} {key} {world} {error} {value} ne ke protocol move left right emptyL emptyR ambient actions catalogue =
  boolExtensional (projectedNativeCheck ne ke protocol left emptyL actions catalogue)
    (projectedNativeCheck ne ke protocol right emptyR (map (renamedGuardAction move) actions) (renamedWordCatalogue {protocol} move actions catalogue))
    (projectedNativeCheckTransports ne ke protocol move left right emptyL emptyR ambient actions catalogue) backward
  where
    0 checkLeft : PackedWord {name} protocol -> Bool
    checkLeft (word ** entries) = projectedNativeCheck ne ke protocol left emptyL word entries

    0 backward : projectedNativeCheck ne ke protocol right emptyR (map (renamedGuardAction move) actions) (renamedWordCatalogue {protocol} move actions catalogue) = True ->
      projectedNativeCheck ne ke protocol left emptyL actions catalogue = True
    backward accepted = trans (sym (cong checkLeft (inverseWordCatalogue {protocol} move actions catalogue)))
      (projectedNativeCheckTransports ne ke protocol (inverseMove move) right left emptyR emptyL (sym ambient)
        (map (renamedGuardAction move) actions) (renamedWordCatalogue {protocol} move actions catalogue) accepted)

||| The common empty-origin verifier has the same Boolean observation on
||| both presentations, including rejection of unsafe/recovery action words.
export
0 projectedNativeCheckEquivariant : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) -> (move : NameBijection name) ->
  (initial : SystemState name key value world error) -> (0 empty : bindings (registry initial) = []) ->
  (actions : List (Action name key value world error)) -> (catalogue : WordCatalogEntries protocol actions) ->
  projectedNativeCheck ne ke protocol initial empty actions catalogue =
  projectedNativeCheck ne ke protocol initial empty (map (renamedGuardAction move) actions) (renamedWordCatalogue {protocol} move actions catalogue)
projectedNativeCheckEquivariant ne ke protocol move initial empty actions catalogue =
  projectedNativeCheckEquivariantBetween ne ke protocol move initial initial empty empty Refl actions catalogue
