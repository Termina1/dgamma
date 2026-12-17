module DGamma.CP5ReachedProjectionCopied

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCursor
import DGamma.CP5ReachedProjectionPlan
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The only runtime capture needed for replay of these generators is the
||| literal reloading cursor of an L-Advance. State-specific table proof
||| fields do not affect its definition on effect probes.
public export
0 CopiedAdvanceInputs :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  Action name key value world error -> SystemState name key value world error -> SystemState name key value world error -> Type
CopiedAdvanceInputs {name} {key} {world} {error} {value} ne (LAdvance actor) original projected =
  RuntimeLookupImage {name} {key} {world} {error} {value}
    (lookupFiber @{ne} actor (registry original)) (lookupFiber @{ne} actor (registry projected))
CopiedAdvanceInputs _ _ _ _ = Unit

||| Exact occurrence copying, not a replay law. Nested original actions may
||| be omitted; every copied action has the same literal tag and its own
||| guards checked separately at the source and projected cuts.
public export
data CopiedReachedTape :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {lStart, lEnd, rStart, rEnd : SystemState name key value world error} ->
  Transitions lStart lEnd -> Transitions rStart rEnd -> Type where
  CopiedEnd :
    {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
    {l, r : SystemState name key value world error} -> CopiedReachedTape ne ke (NoTransitions {state = l}) (NoTransitions {state = r})
  CopiedSkip :
    {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
    {lStart, lMid, lEnd, rStart, rEnd : SystemState name key value world error} ->
    {edge : Transition lStart lMid} -> {left : Transitions lMid lEnd} -> {right : Transitions rStart rEnd} ->
    CopiedReachedTape ne ke left right -> CopiedReachedTape ne ke (MoreTransitions edge left) right
  CopiedTake :
    {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
    {lStart, lMid, lEnd, rStart, rMid, rEnd : SystemState name key value world error} ->
    {left : Transitions lMid lEnd} -> {right : Transitions rMid rEnd} ->
    (action : Action name key value world error) -> (tag : RuleTag) ->
    (0 old : checkedApplyAction @{ne} @{ke} action lStart = Just (tag, lMid)) ->
    (0 projected : checkedApplyAction @{ne} @{ke} action rStart = Just (tag, rMid)) ->
    (0 inputs : CopiedAdvanceInputs ne action lStart rStart) -> (0 safe : cursorSafeLabel action tag = True) -> CopiedReachedTape ne ke left right ->
    CopiedReachedTape ne ke (MoreTransitions {first = lStart} {middle = lMid} {finalState = lEnd}
      (Fired {before = lStart} {afterState = lMid} ne ke action tag old) left)
      (MoreTransitions {first = rStart} {middle = rMid} {finalState = rEnd}
        (Fired {before = rStart} {afterState = rMid} ne ke action tag projected) right)

public export
data CopiedHeadOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {lStart, lEnd : SystemState name key value world error} ->
  (original : Transitions lStart lEnd) -> {rStart, rEnd : SystemState name key value world error} ->
  Transition rStart rEnd -> Type where
  MkCopiedHeadOrigin :
    {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
    {lStart, lEnd, rStart, rEnd : SystemState name key value world error} -> {original : Transitions lStart lEnd} ->
    (before, afterState : SystemState name key value world error) -> (action : Action name key value world error) -> (tag : RuleTag) ->
    (0 old : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
    (0 projected : checkedApplyAction @{ne} @{ke} action rStart = Just (tag, rEnd)) ->
    (0 occurs : OccursIn (Fired {before} {afterState} ne ke action tag old) original) ->
    (0 inputs : CopiedAdvanceInputs ne action before rStart) -> (0 safe : cursorSafeLabel action tag = True) ->
    CopiedHeadOrigin ne ke original (Fired {before = rStart} {afterState = rEnd} ne ke action tag projected)

0 prependCopiedOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {first, middle, final, before, afterState : SystemState name key value world error} ->
  {prior : Transition first middle} -> {later : Transitions middle final} -> {edge : Transition before afterState} ->
  CopiedHeadOrigin ne ke later edge -> CopiedHeadOrigin ne ke (MoreTransitions prior later) edge
prependCopiedOrigin (MkCopiedHeadOrigin before afterState action tag old projected occurs copied safe) =
  MkCopiedHeadOrigin before afterState action tag old projected (OccursLater occurs) copied safe

||| Every selected edge has its original (not just another copy with the
||| same label) and the literal projected cursor image.
export
0 copiedHeadOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {lStart, lEnd, rStart, rEnd, before, afterState : SystemState name key value world error} ->
  {original : Transitions lStart lEnd} -> {projected : Transitions rStart rEnd} ->
  CopiedReachedTape ne ke original projected -> (edge : Transition before afterState) -> OccursIn edge projected ->
  CopiedHeadOrigin ne ke original edge
copiedHeadOrigin CopiedEnd edge occurrence = void (noOccurrenceInEmpty occurrence)
copiedHeadOrigin (CopiedSkip copied) edge occurrence = prependCopiedOrigin (copiedHeadOrigin copied edge occurrence)
copiedHeadOrigin (CopiedTake action tag old projected inputs safe copied) _ OccursHere =
  MkCopiedHeadOrigin _ _ action tag old projected OccursHere inputs safe
copiedHeadOrigin (CopiedTake action tag old projected inputs safe copied) edge (OccursLater earlier) =
  prependCopiedOrigin (copiedHeadOrigin copied edge earlier)
