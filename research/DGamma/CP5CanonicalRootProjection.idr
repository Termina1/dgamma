module DGamma.CP5CanonicalRootProjection

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import Data.Maybe
import Data.List.Elem

import Decidable.Equality

%default total
%unbound_implicits off

public export
isRoot : {name : Type} -> Maybe (Parent name) -> Bool
isRoot (Just Root) = True
isRoot _ = False

public export
rootCommand : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> SystemState name key value world error -> Action name key value world error -> Bool
rootCommand _ _ (OInsert _ Root _) = True
rootCommand ne state (ORetire n) = isRoot (map fiberParent (lookupFiber @{ne} n (registry state)))
rootCommand ne state (ORemove n) = isRoot (map fiberParent (lookupFiber @{ne} n (registry state)))
rootCommand _ _ _ = False

private
0 readRootStep : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {first, cut : SystemState name key value world error} -> (step : Transition first cut) ->
  RootOrchestrationStep ne step -> rootCommand ne first (transitionAction step) = True
readRootStep ne step (RootInsertStep label) = rewrite label in Refl
readRootStep ne step (RootRetireStep fiber found parent label) = rewrite label in rewrite found in rewrite parent in Refl
readRootStep ne step (RootRemoveStep fiber found parent label) = rewrite label in rewrite found in rewrite parent in Refl

private
0 rootFiberAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  (candidate : Maybe (Fiber name key value world error)) -> isRoot (map fiberParent candidate) = True ->
  (fiber : Fiber name key value world error ** (candidate = Just fiber, fiberParent fiber = Root))
rootFiberAt Nothing Refl impossible
rootFiberAt (Just (MkFiber component Root retired table life)) _ = (_ ** (Refl, Refl))
rootFiberAt (Just (MkFiber component (ChildOf _) retired table life)) Refl impossible

export
0 rootStepFromFlag : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {first, cut : SystemState name key value world error} -> (step : Transition first cut) ->
  rootCommand ne first (transitionAction step) = True -> RootOrchestrationStep ne step
rootStepFromFlag ne {first} step = check (transitionAction step) Refl
  where
    0 check : (action : Action name key value world error) -> transitionAction step = action ->
      rootCommand ne first action = True -> RootOrchestrationStep ne step
    check (OInsert _ Root _) label yes = RootInsertStep label
    check (OInsert _ (ChildOf _) _) label Refl impossible
    check (ORetire n) label yes = case rootFiberAt (lookupFiber @{ne} n (registry first)) yes of
      (fiber ** (found, parent)) => RootRetireStep fiber found parent label
    check (ORemove n) label yes = case rootFiberAt (lookupFiber @{ne} n (registry first)) yes of
      (fiber ** (found, parent)) => RootRemoveStep fiber found parent label
    check (LBegin _) _ Refl impossible
    check (LAdvance _) _ Refl impossible
    check (LDivert _) _ Refl impossible
    check (LLeave _) _ Refl impossible
    check (LUnload _) _ Refl impossible

public export
0 rootProjection : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {first, end : SystemState name key value world error} -> Transitions first end ->
  List (Action name key value world error)
rootProjection ne NoTransitions = []
rootProjection ne (MoreTransitions {first} step tail) = if rootCommand ne first (transitionAction step)
  then transitionAction step :: rootProjection ne tail else rootProjection ne tail

private
data RootWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {first, end : SystemState name key value world error} ->
  Transitions first end -> List (Action name key value world error) -> Type where
  RootWordEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {s : SystemState name key value world error} -> RootWord ne (NoTransitions {state = s}) []
  RootWordSkip : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {first, cut, end : SystemState name key value world error} ->
    {word : List (Action name key value world error)} ->
    (step : Transition first cut) -> (tail : Transitions cut end) ->
    (0 rejected : Not (RootOrchestrationStep ne step)) -> RootWord ne tail word -> RootWord ne (MoreTransitions step tail) word
  RootWordKeep : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {first, cut, end : SystemState name key value world error} ->
    {word : List (Action name key value world error)} ->
    (step : Transition first cut) -> (tail : Transitions cut end) -> (input : Action name key value world error) ->
    (0 label : transitionAction step = input) -> (0 known : RootOrchestrationStep ne step) ->
    RootWord ne tail word -> RootWord ne (MoreTransitions step tail) (input :: word)

private
0 rootView : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {first, end : SystemState name key value world error} -> (tape : Transitions first end) ->
  RootWord ne tape (rootProjection ne tape)
rootView ne NoTransitions = RootWordEnd
rootView ne (MoreTransitions {first} step tail) = observe (rootCommand ne first (transitionAction step)) Refl (rootView ne tail)
  where
    0 observe : (flag : Bool) -> rootCommand ne first (transitionAction step) = flag ->
      RootWord ne tail (rootProjection ne tail) -> RootWord ne (MoreTransitions step tail) (rootProjection ne (MoreTransitions step tail))
    observe False checked later = rewrite checked in RootWordSkip step tail
      (\known => absurd (trans (sym checked) (readRootStep ne step known))) later
    observe True checked later = rewrite checked in RootWordKeep step tail (transitionAction step) Refl
      (rootStepFromFlag ne step checked) later

private
0 matchRootViews : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {left : Transitions firstL endL} -> {right : Transitions firstR endR} -> {word : List (Action name key value world error)} ->
  RootWord ne left word -> RootWord ne right word -> SameExternalOrchestration ne left right
matchRootViews (RootWordSkip step tail reject later) right = SkipLeftInternal step tail reject (matchRootViews later right)
matchRootViews left (RootWordSkip step tail reject later) = SkipRightInternal step tail reject (matchRootViews left later)
matchRootViews RootWordEnd RootWordEnd = SameExternalOrchestrationEnd
matchRootViews (RootWordKeep stepL tailL input labelL knownL laterL) (RootWordKeep stepR tailR input labelR knownR laterR) =
  MatchExternalInput input stepL tailL knownL stepR tailR knownR labelL labelR (matchRootViews laterL laterR)

||| Reflection from identical root words to the native two-tape input relation.
export
0 sameRootsFromProjection : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {firstL, endL, firstR, endR : SystemState name key value world error} ->
  (left : Transitions firstL endL) -> (right : Transitions firstR endR) ->
  rootProjection ne left = rootProjection ne right -> SameExternalOrchestration ne left right
sameRootsFromProjection ne left right same = matchRootViews (rootView ne left)
  (replace {p = RootWord ne right} (sym same) (rootView ne right))

public export
0 rootFlags : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {first, end : SystemState name key value world error} -> Transitions first end -> List Bool
rootFlags ne NoTransitions = []
rootFlags ne (MoreTransitions {first} step rest) = rootCommand ne first (transitionAction step) :: rootFlags ne rest

public export
selectFlagged : {a : Type} -> List Bool -> List a -> List a
selectFlagged (True :: flags) (head :: tail) = head :: selectFlagged flags tail
selectFlagged (False :: flags) (_ :: tail) = selectFlagged flags tail
selectFlagged _ _ = []

export
0 rootWordByFlags : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> {tape : Transitions first end} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {word : List (Action name key value world error)} ->
  CanonicalWord ne ke word tape -> rootProjection ne tape = selectFlagged (rootFlags ne tape) word
rootWordByFlags WordEnd = Refl
rootWordByFlags {ne} {first} (WordStep action tag checked rest next) with (rootCommand ne first action)
  rootWordByFlags {ne} {first} (WordStep action tag checked rest next) | True = cong (action ::) (rootWordByFlags next)
  rootWordByFlags {ne} {first} (WordStep action tag checked rest next) | False = rootWordByFlags next

export
0 rootProjectionAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {first, cut, end : SystemState name key value world error} ->
  (left : Transitions first cut) -> (right : Transitions cut end) ->
  rootProjection ne (appendTransitions left right) = rootProjection ne left ++ rootProjection ne right
rootProjectionAppend ne NoTransitions right = Refl
rootProjectionAppend ne (MoreTransitions {first} step rest) right with (rootCommand ne first (transitionAction step))
  rootProjectionAppend ne (MoreTransitions step rest) right | False = rootProjectionAppend ne rest right
  rootProjectionAppend ne (MoreTransitions step rest) right | True = cong (transitionAction step ::) (rootProjectionAppend ne rest right)

export
0 noRootProjection : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {first, end : SystemState name key value world error} -> (tape : Transitions first end) ->
  NoRootOrchestration ne tape -> rootProjection ne tape = []
noRootProjection ne NoTransitions NoRootOrchestrationEnd = Refl
noRootProjection ne (MoreTransitions {first} step tail) (NoRootOrchestrationStep step tail reject next)
  with (rootCommand ne first (transitionAction step)) proof observed
  noRootProjection ne (MoreTransitions step tail) (NoRootOrchestrationStep step tail reject next) | False =
    noRootProjection ne tail next
  noRootProjection ne (MoreTransitions step tail) (NoRootOrchestrationStep step tail reject next) | True =
    void (reject (rootStepFromFlag ne step observed))

private
0 internalFlag : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {first, cut : SystemState name key value world error} ->
  (step : Transition first cut) -> Not (RootOrchestrationStep ne step) ->
  rootCommand ne first (transitionAction step) = False
internalFlag ne {first} step rejected with (rootCommand ne first (transitionAction step)) proof observed
  internalFlag ne step rejected | False = Refl
  internalFlag ne step rejected | True = void (rejected (rootStepFromFlag ne step observed))

||| Read the root-command word from the actual accepted two-tape input
||| derivation. No source classification is inferred from a raw name.
export
0 matchedRootProjection : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {fromL, endL, fromR, endR : SystemState name key value world error} ->
  {left : Transitions fromL endL} -> {right : Transitions fromR endR} ->
  SameExternalOrchestration ne left right -> rootProjection ne left = rootProjection ne right
matchedRootProjection SameExternalOrchestrationEnd = Refl
matchedRootProjection {ne} (SkipLeftInternal step rest reject matched) =
  rewrite internalFlag ne step reject in matchedRootProjection matched
matchedRootProjection {ne} (SkipRightInternal step rest reject matched) =
  rewrite internalFlag ne step reject in matchedRootProjection matched
matchedRootProjection {ne} (MatchExternalInput input left ls rootL right rs rootR labelL labelR matched) =
  rewrite readRootStep ne left rootL in rewrite readRootStep ne right rootR in
  rewrite labelL in rewrite labelR in cong (input ::) (matchedRootProjection matched)

||| Each projected root-command slot comes from a physical source edge.
export
0 rootProjectionOccurs : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {first, end : SystemState name key value world error} -> (trace : Transitions first end) ->
  {action : Action name key value world error} -> Elem action (rootProjection ne trace) -> ActionOccurs action trace
rootProjectionOccurs ne NoTransitions none = void (uninhabited none)
rootProjectionOccurs ne (MoreTransitions {first} step rest) member with (rootCommand ne first (transitionAction step))
  rootProjectionOccurs ne (MoreTransitions step rest) Here | True = ActionOccursHere step rest Refl
  rootProjectionOccurs ne (MoreTransitions step rest) (There later) | True = ActionOccursLater step rest (rootProjectionOccurs ne rest later)
  rootProjectionOccurs ne (MoreTransitions step rest) member | False = ActionOccursLater step rest (rootProjectionOccurs ne rest member)

private
0 rootNotLifecycle : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (state : SystemState name key value world error) -> (action : Action name key value world error) ->
  rootCommand ne state action = True -> isLifecycleAction action = False
rootNotLifecycle ne state (OInsert _ _ _) _ = Refl
rootNotLifecycle ne state (ORetire _) _ = Refl
rootNotLifecycle ne state (ORemove _) _ = Refl
rootNotLifecycle ne state (LBegin _) Refl impossible
rootNotLifecycle ne state (LAdvance _) Refl impossible
rootNotLifecycle ne state (LDivert _) Refl impossible
rootNotLifecycle ne state (LLeave _) Refl impossible
rootNotLifecycle ne state (LUnload _) Refl impossible

export
0 rootProjectionOnlyCommands : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {first, end : SystemState name key value world error} -> (trace : Transitions first end) ->
  {action : Action name key value world error} -> Elem action (rootProjection ne trace) -> isLifecycleAction action = False
rootProjectionOnlyCommands ne NoTransitions none = void (uninhabited none)
rootProjectionOnlyCommands ne (MoreTransitions {first} step rest) member with (rootCommand ne first (transitionAction step)) proof observed
  rootProjectionOnlyCommands ne (MoreTransitions {first} step rest) Here | True = rootNotLifecycle ne first (transitionAction step) observed
  rootProjectionOnlyCommands ne (MoreTransitions step rest) (There later) | True = rootProjectionOnlyCommands ne rest later
  rootProjectionOnlyCommands ne (MoreTransitions step rest) member | False = rootProjectionOnlyCommands ne rest member
