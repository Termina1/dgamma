module DGamma.CP5ExactFinalMask

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ExactOwnerWords
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5L3R48NoUnloadingSuffix
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5L3R65ReadActiveRow
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R62ProgramAt
import DGamma.CP5L3R63PartitionOwnMember
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Whether an actor is in its final episode at the source of the suffix.
||| It must stay installed along the whole suffix and finish Active.
public export
0 exactFinalMask : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> {before, last : SystemState name key value world error} -> Transitions before last -> name -> Bool
exactFinalMask ne (NoTransitions {state}) actor = installedAt @{ne} actor state && supportedActiveAt @{ne} actor state
exactFinalMask ne (MoreTransitions {first} _ tail) actor = installedAt @{ne} actor first && exactFinalMask ne tail actor

0 activeInstalled : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (state : SystemState name key value world error) -> (actor : name) ->
  supportedActiveAt @{ne} actor state = True -> installedAt @{ne} actor state = True
activeInstalled {name} {key} {world} {error} {value} ne state actor active =
  readCell (lookupFiber @{ne} actor (registry state)) Refl
  where
    0 readCell : (found : Maybe (Fiber name key value world error)) -> lookupFiber @{ne} actor (registry state) = found ->
      installedAt @{ne} actor state = True
    readCell Nothing seen = absurd (trans (sym (trans Refl active)) absent)
      where
        0 absent : supportedActiveAt @{ne} actor state = False
        absent = rewrite seen in Refl
    readCell (Just (MkFiber component parent bit table (Active undo view))) seen =
      installedAtFound ne actor state (MkFiber component parent bit table (Active undo view)) seen
    readCell (Just (MkFiber _ _ _ _ (Inactive _))) seen = absurd (trans (sym active) (rewrite seen in Refl))
    readCell (Just (MkFiber _ _ _ _ (Reloading _ _ _))) seen = absurd (trans (sym active) (rewrite seen in Refl))
    readCell (Just (MkFiber _ _ _ _ (Unloading _ _ _))) seen = absurd (trans (sym active) (rewrite seen in Refl))

||| At the reached end the mask is exactly the native Active predicate.
export
0 exactFinalMaskEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (state : SystemState name key value world error) -> (actor : name) ->
  exactFinalMask ne (NoTransitions {state}) actor = supportedActiveAt @{ne} actor state
exactFinalMaskEnd ne state actor with (supportedActiveAt @{ne} actor state) proof checked
  exactFinalMaskEnd ne state actor | True = rewrite activeInstalled ne state actor checked in Refl
  exactFinalMaskEnd ne state actor | False = andFalse (installedAt @{ne} actor state)
  where
    0 andFalse : (b : Bool) -> (b && False) = False
    andFalse False = Refl
    andFalse True = Refl

0 selectedLive : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, cut, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> {physical : Transitions first cut} -> {actor : name} ->
  {selected : List (L3R61Forward whole)} -> {letter : L3R61Forward whole} ->
  Elem letter selected -> L3R62ActorAt ne ke actor whole physical selected -> installedAt @{ne} actor cut = True
selectedLive at (L3R62Off _ _ _ _ _ _) = absurd at
selectedLive {ne} {actor} {cut} at (L3R62On _ _ _ _ _ {component} {parent} {bit} {table} {life} found program _ _) =
  trans (installedAtFound ne actor cut (MkFiber component parent bit table life) found) (live program)
  where
    0 live : {name, key, world, error : Type} -> {value : key -> Type} ->
      {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
      {component : Component key value world error} -> {letters : List (L3R61Forward whole)} ->
      {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      {life : Lifecycle key value world error name (dependencies (componentDependencies component)) (componentProvisions component)} ->
      L3R62ProgramAt {name} {whole} component letters undo life -> installed life = True
    live (L3R62Reloading _ _ _ _ _ _) = Refl
    live (L3R62Active _ _ _) = Refl
    live (L3R62Unloading _ _ _ _ _ _) = Refl

||| Only actual, currently installed owner blocks occur in the normalized
||| physical word, even if a different owner's unload just removed letters.
export
0 exactInventoryLetterInstalled : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, cut, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> {physical : Transitions first cut} -> {letters : List (L3R61Forward whole)} ->
  L3R62Inventory ne ke whole physical letters -> (letter : L3R61Forward whole) -> Elem letter letters ->
  installedAt @{ne} (forwardActor letter) cut = True
exactInventoryLetterInstalled inventory letter member = case actorInventory inventory (forwardActor letter) of
  (_ ** _ ** (split, at)) => selectedLive (l3r63PartitionOwnMember split member Refl) at

0 fromExactMap : {a, b : Type} -> (f : a -> b) -> (word : List a) -> {y : b} -> Elem y (map f word) ->
  (x : a ** (Elem x word, f x = y))
fromExactMap f (_ :: _) Here = (_ ** (Here, Refl))
fromExactMap f (_ :: tail) (There later) = case fromExactMap f tail later of
  (x ** (member, exact)) => (x ** (There member, exact))

||| Advancing the suffix cannot change the retained status of any letter
||| already in the physical word: its owner's source installed bit is true.
export
0 exactFinalMaskStableWord : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, cut, middle, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> {physical : Transitions first cut} -> {letters : List (L3R61Forward whole)} ->
  {stage : name -> Type} -> (encode : SystemState name key value world error -> gamma) ->
  (stageAt : (label : L3R61Forward whole) -> stage (forwardActor label)) ->
  L3R62Inventory ne ke whole physical letters -> (edge : Transition cut middle) -> (tail : Transitions middle last) ->
  (letter : ExactLetter name gamma stage) -> Elem letter (map (exactPhysicalLetter {stage} encode stageAt) letters) ->
  exactFinalMask ne (MoreTransitions edge tail) (letterOwner letter) = exactFinalMask ne tail (letterOwner letter)
exactFinalMaskStableWord {ne} {letters} {stage} encode stageAt inventory edge tail letter member =
  case fromExactMap (exactPhysicalLetter {stage} encode stageAt) letters member of
    (native ** (at, Refl)) => rewrite exactInventoryLetterInstalled inventory native at in Refl

||| A real closing edge immediately makes that owner uninstalled, so
||| its old subword is masked out before the actual unload itself.
export
0 exactMaskClosing : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {before, afterState, final : SystemState name key value world error} ->
  (actor : name) -> (edge : Transition before afterState) -> (tail : Transitions afterState final) ->
  installedAt @{ne} actor afterState = False -> exactFinalMask ne (MoreTransitions edge tail) actor = False
exactMaskClosing ne actor edge (NoTransitions {state}) absent = rewrite absent in andFalse (installedAt @{ne} actor _)
  where
    0 andFalse : (b : Bool) -> (b && False) = False
    andFalse False = Refl
    andFalse True = Refl
exactMaskClosing ne actor edge (MoreTransitions _ tail) absent = rewrite absent in andFalse (installedAt @{ne} actor _)
  where
    0 andFalse : (b : Bool) -> (b && False) = False
    andFalse False = Refl
    andFalse True = Refl

export
0 exactMaskUninstalled : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {before, final : SystemState name key value world error} ->
  (actor : name) -> (suffix : Transitions before final) -> installedAt @{ne} actor before = False -> exactFinalMask ne suffix actor = False
exactMaskUninstalled ne actor NoTransitions absent = rewrite absent in Refl
exactMaskUninstalled ne actor (MoreTransitions _ _) absent = rewrite absent in Refl

export
0 exactMaskForeignSuffix : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {before, middle, final : SystemState name key value world error} ->
  (edge : Transition before middle) -> (suffix : Transitions middle final) -> (actor : name) ->
  installedAt @{ne} actor before = installedAt @{ne} actor middle ->
  exactFinalMask ne (MoreTransitions edge suffix) actor = exactFinalMask ne suffix actor
exactMaskForeignSuffix ne {before} edge suffix actor stable with (installedAt @{ne} actor before) proof bit
  exactMaskForeignSuffix ne edge suffix actor stable | True = Refl
  exactMaskForeignSuffix ne edge suffix actor stable | False = sym (exactMaskUninstalled ne actor suffix (sym stable))

||| The Boolean designation reads back both continuous installation and
||| actual Active at the reached end. Used by committed-provider stability.
export
0 exactMaskCertificate : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> {before, final : SystemState name key value world error} ->
  {suffix : Transitions before final} -> AlignedTransitions name key world error value ne ke suffix ->
  exactFinalMask ne suffix actor = True ->
  (InstalledTrace name key world error value ne ke actor suffix, supportedActiveAt @{ne} actor final = True)
exactMaskCertificate ne ke actor {before} AlignedEnd kept =
  (InstalledEnd (boolAndLeft (installedAt @{ne} actor before) (supportedActiveAt @{ne} actor before) kept),
   boolAndRight (installedAt @{ne} actor before) (supportedActiveAt @{ne} actor before) kept)
exactMaskCertificate ne ke actor (AlignedStep {first} action tag checked rest tail) kept =
  case exactMaskCertificate ne ke actor tail (boolAndRight (installedAt @{ne} actor first) (exactFinalMask ne rest actor) kept) of
    (installed, active) => (InstalledStep action tag checked rest
      (boolAndLeft (installedAt @{ne} actor first) (exactFinalMask ne rest actor) kept) installed, active)

export
0 exactMaskFromInstallation : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {before, final : SystemState name key value world error} ->
  {suffix : Transitions before final} -> InstalledTrace name key world error value ne ke actor suffix ->
  supportedActiveAt @{ne} actor final = True -> exactFinalMask ne suffix actor = True
exactMaskFromInstallation (InstalledEnd installed) active = rewrite installed in active
exactMaskFromInstallation (InstalledStep _ _ _ _ installed tail) active = rewrite installed in exactMaskFromInstallation tail active

export
0 exactMaskNoUnloading : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> (actor : name) -> {before, final : SystemState name key value world error} ->
  {suffix : Transitions before final} -> AlignedTransitions name key world error value ne ke suffix ->
  exactFinalMask ne suffix actor = True -> Not (unloadingEndpoint @{ne} actor before = True)
exactMaskNoUnloading {ne} {ke} actor {final} aligned kept starts =
  case exactMaskCertificate ne ke actor aligned kept of
    (installed, active) => case l3r65ReadActiveRow ne final actor active of
      MkL3R65ActiveRow component parent bit table undo view atEnd =>
        l3r48NoUnloadingSuffix ne ke actor installed (MkFiber component parent bit table (Active undo view)) atEnd Refl starts
