module DGamma.R224ExternalPayload

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.Core
import DGamma.Coeffects
import DGamma.R222MacroOccurrence
import DGamma.R222SerialCheckedReplay
import DGamma.R224PrefixReplay
import Data.List
import Data.Nat
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Keep the full component value on a root OInsert, not the root name.
||| Child registrations, retire/remove and lifecycle contribute nothing.
public export
rootBirthComponentHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> List (Component key value world error)
rootBirthComponentHead (OInsert _ Root component) = [component]
rootBirthComponentHead (OInsert _ (ChildOf _) _) = []
rootBirthComponentHead (ORetire _) = []
rootBirthComponentHead (ORemove _) = []
rootBirthComponentHead (LBegin _) = []
rootBirthComponentHead (LAdvance _) = []
rootBirthComponentHead (LDivert _) = []
rootBirthComponentHead (LLeave _) = []
rootBirthComponentHead (LUnload _) = []

public export
rootBirthComponents : {name, key, world, error : Type} -> {value : key -> Type} ->
  List (Action name key value world error) -> List (Component key value world error)
rootBirthComponents [] = []
rootBirthComponents (action :: rest) = rootBirthComponentHead action ++ rootBirthComponents rest

||| Observe the actual native edge at the head of the trace.
export
0 rootBirthComponentStep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {start, middle, end : SystemState name key value world error} ->
  (step : Transition start middle) -> (rest : Transitions middle end) ->
  rootBirthComponents (macroNativeWord (MoreTransitions step rest)) =
    rootBirthComponentHead (transitionAction step) ++ rootBirthComponents (macroNativeWord rest)
rootBirthComponentStep (Fired _ _ _ _ _) rest = Refl

||| Original external-input matching preserves the full ordered component
||| values. No replay-origin map participates in this fold.
export
0 externalRootComponents :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {a, b, c, d : SystemState name key value world error} ->
  {left : Transitions a b} -> {right : Transitions c d} ->
  SameExternalOrchestration nameEq left right ->
  rootBirthComponents (macroNativeWord left) = rootBirthComponents (macroNativeWord right)
externalRootComponents SameExternalOrchestrationEnd = Refl
externalRootComponents (SkipLeftInternal step rest excluded tail) =
  trans (rootBirthComponentStep step rest)
    (trans (cong (++ rootBirthComponents (macroNativeWord rest)) (absent step excluded)) (externalRootComponents tail))
  where
    0 absent : {a1, a2 : SystemState name key value world error} ->
      (step : Transition a1 a2) -> (RootOrchestrationStep nameEq step -> Void) ->
      rootBirthComponentHead (transitionAction step) = []
    absent step excluded = observe (transitionAction step) Refl
      where
        0 observe : (action : Action name key value world error) -> transitionAction step = action -> rootBirthComponentHead action = []
        observe (OInsert _ Root _) exact = void (excluded (RootInsertStep exact))
        observe (OInsert _ (ChildOf _) _) _ = Refl
        observe (ORetire _) _ = Refl
        observe (ORemove _) _ = Refl
        observe (LBegin _) _ = Refl
        observe (LAdvance _) _ = Refl
        observe (LDivert _) _ = Refl
        observe (LLeave _) _ = Refl
        observe (LUnload _) _ = Refl
externalRootComponents (SkipRightInternal step rest excluded tail) =
  trans (externalRootComponents tail) (sym (trans (rootBirthComponentStep step rest)
    (cong (++ rootBirthComponents (macroNativeWord rest)) (absent step excluded))))
  where
    0 absent : {a1, a2 : SystemState name key value world error} ->
      (step : Transition a1 a2) -> (RootOrchestrationStep nameEq step -> Void) ->
      rootBirthComponentHead (transitionAction step) = []
    absent step excluded = observe (transitionAction step) Refl
      where
        0 observe : (action : Action name key value world error) -> transitionAction step = action -> rootBirthComponentHead action = []
        observe (OInsert _ Root _) exact = void (excluded (RootInsertStep exact))
        observe (OInsert _ (ChildOf _) _) _ = Refl
        observe (ORetire _) _ = Refl
        observe (ORemove _) _ = Refl
        observe (LBegin _) _ = Refl
        observe (LAdvance _) _ = Refl
        observe (LDivert _) _ = Refl
        observe (LLeave _) _ = Refl
        observe (LUnload _) _ = Refl
externalRootComponents (MatchExternalInput action left leftRest leftRoot right rightRest rightRoot leftExact rightExact tail) =
  trans (rootBirthComponentStep left leftRest)
    (trans (cong2 (++) (trans (cong rootBirthComponentHead leftExact) (sym (cong rootBirthComponentHead rightExact)))
      (externalRootComponents tail)) (sym (rootBirthComponentStep right rightRest)))

export
0 rootBirthComponentsAppend :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (left, right : List (Action name key value world error)) ->
  rootBirthComponents (left ++ right) = rootBirthComponents left ++ rootBirthComponents right
rootBirthComponentsAppend [] right = Refl
rootBirthComponentsAppend (action :: rest) right =
  trans (cong (rootBirthComponentHead action ++) (rootBirthComponentsAppend rest right))
    (appendAssociative (rootBirthComponentHead action) (rootBirthComponents rest) (rootBirthComponents right))

||| Renaming may change owner and parent names, but never changes this
||| projection of the literal OInsert component payload.
export
0 renamedRootComponents :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (rename : name -> name) -> (actions : List (Action name key value world error)) ->
  rootBirthComponents (map (macroRenameAction rename) actions) = rootBirthComponents actions
renamedRootComponents rename [] = Refl
renamedRootComponents {name} {key} {world} {error} {value} rename (action :: rest) =
  cong2 (++) (headSame action) (renamedRootComponents rename rest)
  where
    0 headSame : (observed : Action name key value world error) ->
      rootBirthComponentHead (macroRenameAction rename observed) = rootBirthComponentHead observed
    headSame (OInsert _ Root _) = Refl
    headSame (OInsert _ (ChildOf _) _) = Refl
    headSame (ORetire _) = Refl
    headSame (ORemove _) = Refl
    headSame (LBegin _) = Refl
    headSame (LAdvance _) = Refl
    headSame (LDivert _) = Refl
    headSame (LLeave _) = Refl
    headSame (LUnload _) = Refl

||| The unchanged external payload context cancels on both sides, without
||| a decidable equality assumption on full component payloads.
export
0 cancelExternalPayloadContext : {item : Type} -> (prior, left, right, later : List item) ->
  prior ++ (left ++ later) = prior ++ (right ++ later) -> left = right
cancelExternalPayloadContext {item} prior left right later equal =
  peel left right (plusLeftCancel (length later) (length left) (length right)
    (trans (sym (plusCommutative (length left) (length later))) (trans
      (sym (appLength left later)) (trans (cong length (front prior equal))
        (trans (appLength right later) (plusCommutative (length right) (length later)))))))
    (front prior equal)
  where
    0 front : (part : List item) -> part ++ (left ++ later) = part ++ (right ++ later) ->
      left ++ later = right ++ later
    front [] eq = eq
    front (_ :: rest) eq = front rest (snd (consInjective eq))

    0 appLength : (xs, ys : List item) -> length (xs ++ ys) = length xs + length ys
    appLength [] ys = Refl
    appLength (_ :: rest) ys = cong S (appLength rest ys)

    0 peel : (xs, ys : List item) -> length xs = length ys -> xs ++ later = ys ++ later -> xs = ys
    peel [] [] _ _ = Refl
    peel [] (_ :: _) Refl _ impossible
    peel (_ :: _) [] Refl _ impossible
    peel (x :: xs) (y :: ys) same equation = cong2 (::) (fst (consInjective equation))
      (peel xs ys (cong pred same) (snd (consInjective equation)))
