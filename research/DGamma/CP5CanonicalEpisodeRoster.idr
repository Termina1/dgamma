module DGamma.CP5CanonicalEpisodeRoster

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike

import DGamma.CP5L3R48CheckedForeignLookup
import DGamma.CP5L3R48CheckedRetireLookup
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R48UndoSpine
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5L3R65ReadActiveRow
import DGamma.CP5NativeEpisodeAlignment
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| An ordered physical selection, not a reconstruction that merely uses
||| the same action labels. Each slot consumes a distinct native edge.
public export
data NativeSubword : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> Transitions first end ->
  List (Action name key value world error) -> Type where
  EndSubword : {name, key, world, error : Type} -> {value : key -> Type} ->
    {first, end : SystemState name key value world error} -> {tape : Transitions first end} -> NativeSubword tape []
  SkipSubword : {name, key, world, error : Type} -> {value : key -> Type} ->
    {first, cut, end : SystemState name key value world error} -> {tail : Transitions cut end} ->
    {edge : Transition first cut} -> {word : List (Action name key value world error)} ->
    NativeSubword tail word -> NativeSubword (MoreTransitions edge tail) word
  TakeSubword : {name, key, world, error : Type} -> {value : key -> Type} ->
    {first, cut, end : SystemState name key value world error} -> {tail : Transitions cut end} ->
    {edge : Transition first cut} -> {action : Action name key value world error} -> {word : List (Action name key value world error)} ->
    (0 same : transitionAction edge = action) -> NativeSubword tail word -> NativeSubword (MoreTransitions edge tail) (action :: word)

private
0 prefixSubword : {name, key, world, error : Type} -> {value : key -> Type} ->
  {start, cut, end : SystemState name key value world error} -> {later : Transitions cut end} ->
  {word : List (Action name key value world error)} -> (before : Transitions start cut) ->
  NativeSubword later word -> NativeSubword (appendTransitions before later) word
prefixSubword NoTransitions chosen = chosen
prefixSubword (MoreTransitions _ rest) chosen = SkipSubword (prefixSubword rest chosen)

public export
yieldWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {stage : Type} -> name -> List stage -> List (Action name key value world error)
yieldWord actor [] = []
yieldWord actor (_ :: later) = LAdvance actor :: yieldWord actor later

public export
activationWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {stage : Type} -> name -> List stage -> List (Action name key value world error)
activationWord actor [] = [LBegin actor, LAdvance actor]
activationWord actor (step :: rest) = LBegin actor :: yieldWord actor (step :: rest)

private
0 yieldedSubword : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  {program : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {prior, later : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  L3R48UndoSpine ne ke actor component view trace program prior later -> NativeSubword trace (yieldWord actor program)
yieldedSubword {program = []} _ = EndSubword
yieldedSubword {program = _ :: _} (L3R48SpineFrame _ _ _ _ _ _ suffix) = SkipSubword (yieldedSubword suffix)
yieldedSubword {program = _ :: _} (L3R48SpineYield _ _ _ _ _ lifted suffix) =
  TakeSubword (cong transitionAction (nativeEdgeExact lifted)) (yieldedSubword suffix)

export
0 emptyFrameLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {first, cut : SystemState name key value world error} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {prior : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  (parent : Parent name) -> (bit : Bool) -> (table : OwnedTable key value (componentProvisions component)) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  checkedApplyAction @{ne} @{ke} action first = Just (tag, cut) ->
  Either (Not (actor = actionOwner action)) (action = ORetire actor) ->
  lookupFiber @{ne} actor (registry first) = Just (MkFiber component parent bit table (Reloading [] prior view)) ->
  (nextBit : Bool ** lookupFiber @{ne} actor (registry cut) = Just (MkFiber component parent nextBit table (Reloading [] prior view)))
emptyFrameLookup ne ke actor {first} {cut} parent bit table action tag checked (Left distinct) found =
  (bit ** trans (l3r48CheckedForeignLookup ne ke actor first cut action tag checked distinct) found)
emptyFrameLookup ne ke actor {first} {cut} {component} {view} {prior} parent bit table action tag checked (Right retires) found =
  (True ** l3r48CheckedRetireLookup ne ke actor first cut tag (MkFiber component parent bit table (Reloading [] prior view)) found
    (replace {p = \label => checkedApplyAction @{ne} @{ke} label first = Just (tag, cut)} retires checked))

private
0 emptyFinishSubword : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  {prior, later : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  (parent : Parent name) -> (bit : Bool) -> (table : OwnedTable key value (componentProvisions component)) ->
  L3R48UndoSpine ne ke actor component view trace [] prior later ->
  AlignedTransitions name key world error value ne ke trace ->
  lookupFiber @{ne} actor (registry first) = Just (MkFiber component parent bit table (Reloading [] prior view)) ->
  NativeSubword trace [LAdvance actor]
emptyFinishSubword {ne} {ke} {actor} {component} {view} {prior} parent bit table
  (L3R48SpineFrame _ _ _ _ _ role rest) (AlignedStep {first} {middle} action tag checked _ aligned) found =
  case emptyFrameLookup ne ke actor parent bit table action tag checked role found of
    (nextBit ** ready) => SkipSubword (emptyFinishSubword parent nextBit table rest aligned ready)
emptyFinishSubword parent bit table (L3R48SpineEmptyFinish _ _ _ _ _ checked _ _ rest) _ _ = TakeSubword Refl EndSubword
emptyFinishSubword parent bit table (L3R48SpineDone _ _ _ _ _ _ source _) aligned found =
  void (disjoint (justInjective (trans (sym found) source)) Refl Refl)
  where
    0 disjoint : {a, b : Fiber name key value world error} -> a = b ->
      isActive (fiberLifecycle a) = False -> isActive (fiberLifecycle b) = True -> Void
    disjoint Refl no yes = absurd (trans (sym no) yes)

export
0 installedAlignment : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {first, end : SystemState name key value world error} ->
  {trace : Transitions first end} -> InstalledTrace name key world error value ne ke actor trace ->
  AlignedTransitions name key world error value ne ke trace
installedAlignment (InstalledEnd _) = AlignedEnd
installedAlignment (InstalledStep action tag checked rest _ tail) = AlignedStep action tag checked rest (installedAlignment tail)

export
0 actualActivationSubword : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {first, end : SystemState name key value world error} ->
  {trace : Transitions first end} -> {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  L3R48OriginalUndo ne ke actor trace component parent bit table undo view -> NativeSubword trace (activationWord actor (componentProgram component))
actualActivationSubword {name} {key} {world} {error} {value} {ne} {ke} {actor} {trace} {component} {parent} {undo} {view} original =
  read (componentProgram component) (nativeOpening original) (nativeSeedTable original) (nativeOpeningLookup original) (originalUndoSpine original)
  where
    0 read : (program : List (StepEffect key value world error
        (dependencies (componentDependencies component)) (componentProvisions component))) ->
      (opening : LastOpeningResult name key world error value ne ke actor trace) ->
      (seed : OwnedTable key value (componentProvisions component)) ->
      lookupFiber @{ne} actor (registry (openingStart opening)) = Just (MkFiber component parent False seed (Reloading program id view)) ->
      L3R48UndoSpine ne ke actor component view (traceAfterLastOpening opening) program id undo ->
      NativeSubword trace (activationWord actor program)
    read [] (MkLastOpeningResult _ _ before (MkBeginStep fires) after split installed) seed ready spine =
      replace {p = \tape => NativeSubword tape [LBegin actor, LAdvance actor]} split
        (prefixSubword before (TakeSubword Refl (emptyFinishSubword parent False seed spine (installedAlignment installed) ready)))
    read (step :: rest) (MkLastOpeningResult _ _ before (MkBeginStep fires) after split installed) seed ready spine =
      replace {p = \tape => NativeSubword tape (activationWord actor (step :: rest))} split
        (prefixSubword before (TakeSubword Refl (yieldedSubword spine)))

||| One common support-ranked row: program positions give the fixed order
||| within the episode, including the real Finish of an empty program.
public export
record PairedSupportedActivation {name, key, world, error : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key} {initial, endL, endR : SystemState name key value world error}
  {left : Transitions initial endL} {right : Transitions initial endR}
  (inputs : SameOrchestrationModuloGenerated ne ke left right) (actor : name) where
  constructor MkPairedSupportedActivation
  0 activationComponent : Component key value world error
  0 leftPhysicalActivation : NativeSubword left (activationWord actor (componentProgram activationComponent))
  0 rightPhysicalActivation : NativeSubword right (activationWord
    (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (componentProgram activationComponent))
  0 leftActivationRow : L3R65ActiveRow ne endL actor
  0 rightActivationRow : L3R65ActiveRow ne endR (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
  0 leftActivationComponent : activeComponent leftActivationRow = activationComponent
  0 rightActivationComponent : activeComponent rightActivationRow = activationComponent

||| Native Part (2)'s bilateral Active lookup provides the actual Part (1)
||| lifecycle slots. Use the same literal program on both sides, never a
||| count of arbitrary intervening orchestration or discarded closing steps.
export
0 pairedSupportedActivation : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> NativeEpisodeInputs protocol inputs ->
  (actor : name) -> isSupported @{ne} @{ke} actor endL = True -> PairedSupportedActivation inputs actor
pairedSupportedActivation {ne} {endL} inputs cap actor supported =
  pair (l3r65ReadActiveRow ne endL actor (trans (sym (replaySupportMatchesActive (nativeLeftReplay cap) actor)) supported))
  where
    0 pair : L3R65ActiveRow ne endL actor -> PairedSupportedActivation inputs actor
    pair row = pack row (nativeActiveEpisodePair inputs (nativePaired cap) (nativeLeftUnique cap) (nativeRightUnique cap)
      (nativeLeftReplay cap) (nativeRightReplay cap) actor row)
      where
        0 pack : (row : L3R65ActiveRow ne endL actor) ->
          L3R48OriginalUndoPair inputs actor (activeComponent row) (activeParent row) (activeBit row) (activeTable row) (activeUndo row) (activeView row) ->
          PairedSupportedActivation inputs actor
        pack row paired = MkPairedSupportedActivation (activeComponent row)
          (actualActivationSubword (leftOriginalUndo paired)) (actualActivationSubword (rightOriginalUndo paired)) row
          (MkL3R65ActiveRow (activeComponent row) (peerUndoParent paired) (peerUndoBit paired) (peerUndoTable paired)
            (peerStoredUndo paired) (peerUndoView paired) (originalUndoLookup (rightOriginalUndo paired))) Refl Refl

public export
record PairedActivationRoster {name, key, world, error : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key} {initial, endL, endR : SystemState name key value world error}
  {left : Transitions initial endL} {right : Transitions initial endR}
  (inputs : SameOrchestrationModuloGenerated ne ke left right) where
  constructor MkPairedActivationRoster
  0 rosterSupportOrder : SupportOrderingCapital name key world error value ne ke endL
  0 rosterActivation : (actor : name) -> Elem actor (orderedSupportNames rosterSupportOrder) -> PairedSupportedActivation inputs actor

||| Support rank selects the row order (with the reference side's fixed support
||| ties). The per-row chronological suffixes are still native and separate.
export
0 pairedActivationRoster : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> {right : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> NativeEpisodeInputs protocol inputs -> PairedActivationRoster inputs
pairedActivationRoster {name} {key} {world} {error} {value} ne ke protocol {endL} left inputs cap =
  pack (supportOrderingSpike ne ke protocol left (nativeLeftReplay cap))
  where
    0 pack : (ordered : SupportOrderingCapital name key world error value ne ke endL) -> PairedActivationRoster inputs
    pack ordered = MkPairedActivationRoster ordered (\actor, member =>
      pairedSupportedActivation inputs cap actor (orderSound (orderedSupportLinearization ordered) actor member))

||| Read one selected lifecycle slot back to the original physical tape.
export
0 nativeSubwordMember : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  {word : List (Action name key value world error)} -> {action : Action name key value world error} ->
  NativeSubword trace word -> Elem action word -> ActionOccurs action trace
nativeSubwordMember EndSubword none = void (uninhabited none)
nativeSubwordMember (SkipSubword {edge} {tail} later) member = ActionOccursLater edge tail (nativeSubwordMember later member)
nativeSubwordMember (TakeSubword {edge} {tail} exact later) Here = ActionOccursHere edge tail exact
nativeSubwordMember (TakeSubword {edge} {tail} _ later) (There member) = ActionOccursLater edge tail (nativeSubwordMember later member)

||| The reference namespace's actual Active row at a common support slot.
export
0 referenceActiveAtSupport : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> NativeEpisodeInputs protocol inputs ->
  (actor : name) -> isSupported @{ne} @{ke} actor endL = True ->
  L3R65ActiveRow ne endR (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
referenceActiveAtSupport {ne} {endL} inputs cap actor supported =
  opened (l3r65ReadActiveRow ne endL actor (trans (sym (replaySupportMatchesActive (nativeLeftReplay cap) actor)) supported))
  where
    0 opened : L3R65ActiveRow ne endL actor -> L3R65ActiveRow ne endR (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
    opened row = build row (nativeActiveEpisodePair inputs (nativePaired cap) (nativeLeftUnique cap) (nativeRightUnique cap)
      (nativeLeftReplay cap) (nativeRightReplay cap) actor row)
      where
        0 build : (row : L3R65ActiveRow ne endL actor) ->
          L3R48OriginalUndoPair inputs actor (activeComponent row) (activeParent row) (activeBit row) (activeTable row) (activeUndo row) (activeView row) ->
          L3R65ActiveRow ne endR (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
        build row pair = MkL3R65ActiveRow (activeComponent row) (peerUndoParent pair) (peerUndoBit pair)
          (peerUndoTable pair) (peerStoredUndo pair) (peerUndoView pair) (originalUndoLookup (rightOriginalUndo pair))
