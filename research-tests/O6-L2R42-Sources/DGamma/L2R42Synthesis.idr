module DGamma.L2R42Synthesis

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.L2R41ReleaseScript
import DGamma.L2R42Select
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| One actual occurrence removed while retaining the other actors in
||| order. This independent word-only certificate contains no script.
public export
data ReleasePick : {name : Type} -> name -> List name -> List name -> Type where
  PickFront : {name : Type} -> {chosen : name} -> {later : List name} ->
    ReleasePick chosen (chosen :: later) later
  PickSkip : {name : Type} -> {chosen : name} -> {before, rest : List name} ->
    (kept : name) -> ReleasePick chosen before rest -> ReleasePick chosen (kept :: before) (kept :: rest)

||| Select the first matching occurrence, or disprove every selection.
||| The retained word is the result of the search, not an input index.
export
pickRelease : {name : Type} -> (ne : DecEq name) -> (chosen : name) -> (before : List name) ->
  Dec (rest : List name ** ReleasePick chosen before rest)
pickRelease ne chosen [] = No (\(_ ** selected) => case selected of _ impossible)
pickRelease ne chosen (head :: tail) = case decEq @{ne} chosen head of
  Yes Refl => Yes (tail ** PickFront)
  No different => case pickRelease ne chosen tail of
    Yes (rest ** selected) => Yes (head :: rest ** PickSkip head selected)
    No absent => No (\(_ ** selected) => case selected of
      PickFront => different Refl
      PickSkip _ inner => absent (_ ** inner))

||| Compile the physical selection into adjacent moves. Other occurrences
||| keep their relative order; this is not just a membership permutation.
export
releasePickOrder : {name : Type} -> (chosen : name) -> {before, rest : List name} ->
  ReleasePick chosen before rest -> ReleaseOrder before (chosen :: rest)
releasePickOrder chosen {rest} PickFront = OrderIdentity (chosen :: rest)
releasePickOrder chosen (PickSkip {rest = tail} kept selected) =
  OrderThen (OrderBelow kept (releasePickOrder chosen selected)) (swapReleaseHeads kept chosen tail)

||| Consume only the observed selection, then plan the actual retained
||| word under its new head. This factored shape permits exact readback.
export
extendReleasePlan : {name : Type} -> {before, tail : List name} -> (chosen : name) ->
  Dec (rest : List name ** ReleasePick chosen before rest) ->
  ((rest : List name) -> Maybe (ReleaseOrder rest tail)) ->
  Maybe (ReleaseOrder before (chosen :: tail))
extendReleasePlan chosen (No _) below = Nothing
extendReleasePlan chosen (Yes (rest ** picked)) below =
  map (\move => OrderThen (releasePickOrder chosen picked) (OrderBelow chosen move)) (below rest)

||| Synthesize an indexed script from two ordinary finite words. Every
||| successful result has exactly these input and output indices. A missing
||| actor or a leftover occurrence is returned as Nothing, never skipped.
export
planRelease : {name : Type} -> (ne : DecEq name) -> (before, after : List name) ->
  Maybe (ReleaseOrder before after)
planRelease ne [] [] = Just (OrderIdentity [])
planRelease ne (_ :: _) [] = Nothing
planRelease ne before (head :: tail) = extendReleasePlan head (pickRelease ne head before)
  (\remaining => planRelease ne remaining tail)

||| Expose the planner's head equation without requiring a consumer to
||| unfold an opaque export. Recursive calls still use the same planner.
export
0 planReleaseEquation : {name : Type} -> (ne : DecEq name) -> (before, after : List name) ->
  planRelease ne before after = case after of
    [] => case before of
      [] => Just (OrderIdentity [])
      _ :: _ => Nothing
    chosen :: tail => extendReleasePlan chosen (pickRelease ne chosen before)
      (\remaining => planRelease ne remaining tail)
planReleaseEquation ne [] [] = Refl
planReleaseEquation ne (_ :: _) [] = Refl
planReleaseEquation ne [] (_ :: _) = Refl
planReleaseEquation ne (_ :: _) (_ :: _) = Refl

||| Readback in the successful consumer-shaped branch.
export
0 selectedReleaseEquation : {name : Type} -> {before, tail : List name} -> (chosen : name) ->
  (remaining : List name) -> (selected : ReleasePick chosen before remaining) ->
  (below : (rest : List name) -> Maybe (ReleaseOrder rest tail)) ->
  extendReleasePlan chosen (Yes (remaining ** selected)) below =
    map (\move => OrderThen (releasePickOrder chosen selected) (OrderBelow chosen move)) (below remaining)
selectedReleaseEquation _ _ _ _ = Refl

||| Positive readback at the head, independently of dictionary internals.
export
0 pickReleaseAtHead : {name : Type} -> (ne : DecEq name) -> (chosen : name) -> (tail : List name) ->
  pickRelease ne chosen (chosen :: tail) = Yes (tail ** PickFront)
pickReleaseAtHead {name} ne chosen tail = onDecision (decEq @{ne} chosen chosen) Refl
  where
    0 onDecision : (decision : Dec (chosen = chosen)) -> (0 readback : decEq @{ne} chosen chosen = decision) ->
      pickRelease ne chosen (chosen :: tail) = Yes (tail ** PickFront)
    onDecision (Yes Refl) observed = rewrite observed in Refl
    onDecision (No noEqual) observed = void (noEqual Refl)

||| Positive readback past a verified nonmatch; the skipped name is
||| retained in the actual result word.
export
0 pickReleasePastHead : {name : Type} -> (ne : DecEq name) -> (chosen, kept : name) ->
  (tail, remaining : List name) -> (selected : ReleasePick chosen tail remaining) ->
  (0 different : Not (chosen = kept)) -> (0 found : pickRelease ne chosen tail = Yes (remaining ** selected)) ->
  pickRelease ne chosen (kept :: tail) = Yes (kept :: remaining ** PickSkip kept selected)
pickReleasePastHead ne chosen kept tail remaining selected different found = onDecision (decEq @{ne} chosen kept) Refl
  where
    0 onDecision : (decision : Dec (chosen = kept)) -> (0 readback : decEq @{ne} chosen kept = decision) ->
      pickRelease ne chosen (kept :: tail) = Yes (kept :: remaining ** PickSkip kept selected)
    onDecision (Yes same) _ = void (different same)
    onDecision (No _) observed = rewrite observed in rewrite found in Refl
