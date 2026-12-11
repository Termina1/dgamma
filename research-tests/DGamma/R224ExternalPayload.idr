module DGamma.R224ExternalPayload

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.Core
import DGamma.Coeffects
import DGamma.R222MacroOccurrence
import DGamma.R222SerialCheckedReplay
import DGamma.R222SerialReplayR214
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

||| Necessary order law on actual native slices and the actual reached
||| replay trace. The common anchor and the suffix word come from the
||| construction, not from identifying an operational origin with an input.
export
0 swappedCutComponentsMustCommute :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {initial, cut, middle, exit, oldEnd : SystemState name key value world error} ->
  (anchor : Transitions initial cut) -> (left : Transitions cut middle) -> (right : Transitions middle exit) ->
  (after : Transitions exit oldEnd) -> (names : NameBijection name) ->
  (reached : LiteralPrefixReplay name key world error value nameEq keyEq anchor
    (map (macroRenameAction (renameForward names)) (macroNativeWord right))
    (map (macroRenameAction (renameForward names)) (macroNativeWord left)) (macroNativeWord after)) ->
  SameExternalOrchestration nameEq (appendTransitions anchor (appendTransitions left (appendTransitions right after)))
    (literalPrefixReached anchor reached) ->
  rootBirthComponents (macroNativeWord left) ++ rootBirthComponents (macroNativeWord right) =
    rootBirthComponents (macroNativeWord right) ++ rootBirthComponents (macroNativeWord left)
swappedCutComponentsMustCommute {name} {key} {world} {error} {value} anchor left right after names reached external =
  cancelExternalPayloadContext (rootBirthComponents (macroNativeWord anchor))
    (rootBirthComponents (macroNativeWord left) ++ rootBirthComponents (macroNativeWord right))
    (rootBirthComponents (macroNativeWord right) ++ rootBirthComponents (macroNativeWord left))
    (rootBirthComponents (macroNativeWord after))
    (trans (sym oldShape) (trans (externalRootComponents external) newShape))
  where
    0 nativeAppend : {a1, a2, a3 : SystemState name key value world error} -> (x : Transitions a1 a2) ->
      (y : Transitions a2 a3) -> macroNativeWord (appendTransitions x y) = macroNativeWord x ++ macroNativeWord y
    nativeAppend NoTransitions y = Refl
    nativeAppend (MoreTransitions (Fired _ _ action _ _) rest) y = cong (action ::) (nativeAppend rest y)

    0 projectWords : (p, x, y, s : List (Action name key value world error)) ->
      rootBirthComponents (p ++ (x ++ (y ++ s))) = rootBirthComponents p ++
        ((rootBirthComponents x ++ rootBirthComponents y) ++ rootBirthComponents s)
    projectWords p x y s = trans (rootBirthComponentsAppend p (x ++ (y ++ s)))
      (cong (rootBirthComponents p ++) (trans (rootBirthComponentsAppend x (y ++ s))
        (trans (cong (rootBirthComponents x ++) (rootBirthComponentsAppend y s))
          (appendAssociative (rootBirthComponents x) (rootBirthComponents y) (rootBirthComponents s)))))

    0 oldShape : rootBirthComponents (macroNativeWord (appendTransitions anchor (appendTransitions left (appendTransitions right after)))) =
      rootBirthComponents (macroNativeWord anchor) ++ ((rootBirthComponents (macroNativeWord left) ++
        rootBirthComponents (macroNativeWord right)) ++ rootBirthComponents (macroNativeWord after))
    oldShape = trans (cong rootBirthComponents (trans (nativeAppend anchor (appendTransitions left (appendTransitions right after)))
      (cong (macroNativeWord anchor ++) (trans (nativeAppend left (appendTransitions right after))
        (cong (macroNativeWord left ++) (nativeAppend right after))))))
      (projectWords (macroNativeWord anchor) (macroNativeWord left) (macroNativeWord right) (macroNativeWord after))

    0 newShape : rootBirthComponents (macroNativeWord (literalPrefixReached anchor reached)) =
      rootBirthComponents (macroNativeWord anchor) ++ ((rootBirthComponents (macroNativeWord right) ++
        rootBirthComponents (macroNativeWord left)) ++ rootBirthComponents (macroNativeWord after))
    newShape = trans (cong rootBirthComponents (prefixReplayExactWord anchor reached))
      (trans (projectWords (macroNativeWord anchor) (map (macroRenameAction (renameForward names)) (macroNativeWord right))
        (map (macroRenameAction (renameForward names)) (macroNativeWord left)) (macroNativeWord after))
        (cong (\pair => rootBirthComponents (macroNativeWord anchor) ++ (pair ++ rootBirthComponents (macroNativeWord after)))
          (cong2 (++) (renamedRootComponents (renameForward names) (macroNativeWord right))
            (renamedRootComponents (renameForward names) (macroNativeWord left)))))

||| Conditional obstruction for unequal singleton payloads. This does not
||| exhibit a sanctioned old replay or a counterexample to its theorem.
export
0 unequalSingletonCutComponents :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {initial, cut, middle, exit, oldEnd : SystemState name key value world error} ->
  (anchor : Transitions initial cut) -> (left : Transitions cut middle) -> (right : Transitions middle exit) ->
  (after : Transitions exit oldEnd) -> (names : NameBijection name) ->
  (reached : LiteralPrefixReplay name key world error value nameEq keyEq anchor
    (map (macroRenameAction (renameForward names)) (macroNativeWord right))
    (map (macroRenameAction (renameForward names)) (macroNativeWord left)) (macroNativeWord after)) ->
  {leftComponent, rightComponent : Component key value world error} ->
  rootBirthComponents (macroNativeWord left) = [leftComponent] ->
  rootBirthComponents (macroNativeWord right) = [rightComponent] ->
  Not (leftComponent = rightComponent) ->
  Not (SameExternalOrchestration nameEq (appendTransitions anchor (appendTransitions left (appendTransitions right after)))
    (literalPrefixReached anchor reached))
unequalSingletonCutComponents anchor left right after names reached leftOne rightOne different external =
  different (fst (consInjective (trans (sym (cong2 (++) leftOne rightOne))
    (trans (swappedCutComponentsMustCommute anchor left right after names reached external) (cong2 (++) rightOne leftOne)))))
