module DGamma.CP5CanonicalGuardSearch

import DGamma.Calculus
import DGamma.Coeffects

import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalGuardLinearization
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

public export
data LexPriority : (rank : Nat -> Nat) -> List Nat -> List Nat -> Type where
  EndPriority : {rank : Nat -> Nat} -> {ys : List Nat} -> LexPriority rank [] ys
  SamePriorityHead : {rank : Nat -> Nat} -> {head : Nat} -> {xs, ys : List Nat} ->
    LexPriority rank xs ys -> LexPriority rank (head :: xs) (head :: ys)
  BetterPriorityHead : {rank : Nat -> Nat} -> {x, y : Nat} -> {xs, ys : List Nat} ->
    Not (x = y) -> Prefer rank x y -> LexPriority rank (x :: xs) (y :: ys)

private
lexCompare : (rank : Nat -> Nat) -> (xs, ys : List Nat) -> Either (LexPriority rank xs ys) (LexPriority rank ys xs)
lexCompare rank [] ys = Left EndPriority
lexCompare rank (x :: xs) [] = Right EndPriority
lexCompare rank (x :: xs) (y :: ys) with (decEq x y)
  lexCompare rank (x :: xs) (x :: ys) | Yes Refl = case lexCompare rank xs ys of
    Left first => Left (SamePriorityHead first)
    Right second => Right (SamePriorityHead second)
  lexCompare rank (x :: xs) (y :: ys) | No different = case preferTotal rank x y of
    Left first => Left (BetterPriorityHead different first)
    Right second => Right (BetterPriorityHead (\equal => different (sym equal)) second)

private
0 lexCompose : {rank : Nat -> Nat} -> {xs, ys, zs : List Nat} ->
  LexPriority rank xs ys -> LexPriority rank ys zs -> LexPriority rank xs zs
lexCompose EndPriority _ = EndPriority
lexCompose (SamePriorityHead a) (SamePriorityHead b) = SamePriorityHead (lexCompose a b)
lexCompose (SamePriorityHead _) (BetterPriorityHead n b) = BetterPriorityHead n b
lexCompose (BetterPriorityHead n a) (SamePriorityHead _) = BetterPriorityHead n a
lexCompose {rank} (BetterPriorityHead distinct a) (BetterPriorityHead _ b) = BetterPriorityHead
  (\xz => distinct (preferUnique a (rebase xz b))) (preferTransitive a b)
  where
    0 rebase : {x, y, z : Nat} -> x = z -> Prefer rank y z -> Prefer rank y x
    rebase Refl pref = pref

private
0 lexUnique : {rank : Nat -> Nat} -> {xs, ys : List Nat} ->
  LexPriority rank xs ys -> LexPriority rank ys xs -> xs = ys
lexUnique EndPriority EndPriority = Refl
lexUnique (SamePriorityHead {head} a) (SamePriorityHead b) = cong (head ::) (lexUnique a b)
lexUnique (SamePriorityHead _) (BetterPriorityHead distinct _) = void (distinct Refl)
lexUnique (BetterPriorityHead distinct _) (SamePriorityHead _) = void (distinct Refl)
lexUnique (BetterPriorityHead distinct a) (BetterPriorityHead _ b) = void (distinct (preferUnique a b))

private
0 lexReflexive : (rank : Nat -> Nat) -> (xs : List Nat) -> LexPriority rank xs xs
lexReflexive rank [] = EndPriority
lexReflexive rank (_ :: tail) = SamePriorityHead (lexReflexive rank tail)

||| Insertion-based enumeration needs no equality on component closures.
||| We permute stable occurrence IDs, then interpret their attached actions.
public export
insertChoices : (node : Nat) -> List Nat -> List (List Nat)
insertChoices node [] = [[node]]
insertChoices node (head :: tail) = (node :: head :: tail) :: map (head ::) (insertChoices node tail)

public export
extendOccurrenceOrders : Nat -> List (List Nat) -> List (List Nat)
extendOccurrenceOrders node [] = []
extendOccurrenceOrders node (head :: tail) = insertChoices node head ++ extendOccurrenceOrders node tail

public export
allOccurrenceOrders : List Nat -> List (List Nat)
allOccurrenceOrders [] = [[]]
allOccurrenceOrders (head :: tail) = extendOccurrenceOrders head (allOccurrenceOrders tail)

public export
data InsertOccurrence : Nat -> List Nat -> List Nat -> Type where
  OccurrenceFirst : {node : Nat} -> {tail : List Nat} -> InsertOccurrence node tail (node :: tail)
  OccurrenceLater : {node, head : Nat} -> {left, right : List Nat} ->
    InsertOccurrence node left right -> InsertOccurrence node (head :: left) (head :: right)

public export
data Reorders : List Nat -> List Nat -> Type where
  EmptyReorder : Reorders [] []
  InsertReorder : {node : Nat} -> {pool, tail, order : List Nat} ->
    Reorders pool tail -> InsertOccurrence node tail order -> Reorders (node :: pool) order

private
0 mapMembership : {a, b : Type} -> {x : a} -> {xs : List a} -> (f : a -> b) -> Elem x xs -> Elem (f x) (map f xs)
mapMembership f Here = Here
mapMembership f (There later) = There (mapMembership f later)

private
0 earlierMembership : {a : Type} -> {x : a} -> {left : List a} -> (right : List a) -> Elem x left -> Elem x (left ++ right)
earlierMembership right Here = Here
earlierMembership right (There later) = There (earlierMembership right later)

private
0 laterMembership : {a : Type} -> {x : a} -> {right : List a} -> (left : List a) -> Elem x right -> Elem x (left ++ right)
laterMembership [] member = member
laterMembership (_ :: tail) member = There (laterMembership tail member)

private
0 insertCovered : {node : Nat} -> {tail, order : List Nat} -> InsertOccurrence node tail order -> Elem order (insertChoices node tail)
insertCovered {tail = []} OccurrenceFirst = Here
insertCovered {tail = _ :: _} OccurrenceFirst = Here
insertCovered (OccurrenceLater {head} rest) = There (mapMembership (head ::) (insertCovered rest))

private
0 insertMemberInSomeOrder : {node : Nat} -> {remainder, order : List Nat} ->
  (alternatives : List (List Nat)) -> Elem remainder alternatives -> Elem order (insertChoices node remainder) ->
  Elem order (extendOccurrenceOrders node alternatives)
insertMemberInSomeOrder {node} (current :: rest) Here inserted = earlierMembership (extendOccurrenceOrders node rest) inserted
insertMemberInSomeOrder {node} (current :: rest) (There later) inserted =
  laterMembership (insertChoices node current) (insertMemberInSomeOrder rest later inserted)

export
0 occurrenceEnumerationCovers : {pool, order : List Nat} -> Reorders pool order -> Elem order (allOccurrenceOrders pool)
occurrenceEnumerationCovers EmptyReorder = Here
occurrenceEnumerationCovers (InsertReorder {pool} rest insert) =
  insertMemberInSomeOrder (allOccurrenceOrders pool) (occurrenceEnumerationCovers rest) (insertCovered insert)

||| Guard rechecking ties the chosen occurrence word to an actual native
||| tape. Neither an early root order nor a source reuse orientation is used.
||| The checker also validates quietness, no failures, and actual provision
||| totality. Catalog discipline and independence transport are distinct
||| obligations when deriving the full paper normalizer from this kernel.
public export
record GuardCheckedWord (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (initial : SystemState name key value world error)
  (edge : Nat -> Nat -> Bool) (label : Nat -> Action name key value world error) (ids : List Nat) where
  constructor MkGuardCheckedWord
  0 chosenChronology : Chronology edge ids
  checkedWordRun : CanonicalWordRun ne ke initial (map label ids)
  0 quietResult : quiet @{ne} @{ke} (certifiedFinal (wordExecution checkedWordRun)) = True
  0 healthyResult : noFailedFibers (certifiedFinal (wordExecution checkedWordRun)) = True

export
0 checkGuardCandidate : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (initial : SystemState name key value world error) ->
  (edge : Nat -> Nat -> Bool) -> (label : Nat -> Action name key value world error) -> (ids : List Nat) ->
  Maybe (GuardCheckedWord name key world error value ne ke initial edge label ids)
checkGuardCandidate ne ke initial edge label ids = case checkChronology edge ids of
  Nothing => Nothing
  Just topo => case checkCanonicalWord ne ke initial (map label ids) of
    Nothing => Nothing
    Just native => case decEq (quiet @{ne} @{ke} (certifiedFinal (wordExecution native))) True of
      No _ => Nothing
      Yes quietEnd => case decEq (noFailedFibers (certifiedFinal (wordExecution native))) True of
        No _ => Nothing
        Yes healthy => Just (MkGuardCheckedWord topo native quietEnd healthy)

public export
record LeastCheckedWord (rank : Nat -> Nat) (valid : List Nat -> Type)
  (check : (ids : List Nat) -> Maybe (valid ids)) (attempts : List (List Nat)) where
  constructor MkLeastCheckedWord
  selectedWord : List Nat
  selectedWitness : valid selectedWord
  0 enumerated : Elem selectedWord attempts
  0 actuallyChecked : isJust (check selectedWord) = True
  0 preferredAmongChecked : (other : List Nat) -> Elem other attempts ->
    isJust (check other) = True -> LexPriority rank selectedWord other

public export
data WordCheckSearch : (rank : Nat -> Nat) -> (valid : List Nat -> Type) ->
  ((ids : List Nat) -> Maybe (valid ids)) -> List (List Nat) -> Type where
  NoCheckedWord : {rank : Nat -> Nat} -> {valid : List Nat -> Type} -> {check : (ids : List Nat) -> Maybe (valid ids)} ->
    {attempts : List (List Nat)} ->
    (0 absent : (ids : List Nat) -> Elem ids attempts -> isJust (check ids) = True -> Void) ->
    WordCheckSearch rank valid check attempts
  FoundLeastWord : {rank : Nat -> Nat} -> {valid : List Nat -> Type} -> {check : (ids : List Nat) -> Maybe (valid ids)} ->
    {attempts : List (List Nat)} -> LeastCheckedWord rank valid check attempts -> WordCheckSearch rank valid check attempts

private
0 leastChecked : (rank : Nat -> Nat) -> (valid : List Nat -> Type) -> (check : (ids : List Nat) -> Maybe (valid ids)) ->
  (attempts : List (List Nat)) -> WordCheckSearch rank valid check attempts
leastChecked rank valid check [] = NoCheckedWord (\_, member, _ => void (uninhabited member))
leastChecked rank valid check (head :: tail) = add (check head) Refl (leastChecked rank valid check tail)
  where
    0 add : (observed : Maybe (valid head)) -> check head = observed -> WordCheckSearch rank valid check tail ->
      WordCheckSearch rank valid check (head :: tail)
    add Nothing seen (NoCheckedWord none) = NoCheckedWord absent
      where
        0 absent : (ids : List Nat) -> Elem ids (head :: tail) -> isJust (check ids) = True -> Void
        absent _ Here yes = absurd (trans (sym (cong isJust seen)) yes)
        absent ids (There later) yes = none ids later yes
    add Nothing seen (FoundLeastWord best) = FoundLeastWord (MkLeastCheckedWord (selectedWord best)
      (selectedWitness best) (There (enumerated best)) (actuallyChecked best) prefers)
      where
        0 prefers : (ids : List Nat) -> Elem ids (head :: tail) -> isJust (check ids) = True -> LexPriority rank (selectedWord best) ids
        prefers _ Here yes = void (absurd (trans (sym (cong isJust seen)) yes))
        prefers ids (There later) yes = preferredAmongChecked best ids later yes
    add (Just actual) seen (NoCheckedWord none) = FoundLeastWord (MkLeastCheckedWord head actual Here (cong isJust seen) prefers)
      where
        0 prefers : (ids : List Nat) -> Elem ids (head :: tail) -> isJust (check ids) = True -> LexPriority rank head ids
        prefers _ Here _ = lexReflexive rank head
        prefers ids (There later) yes = void (none ids later yes)
    add (Just actual) seen (FoundLeastWord best) = case lexCompare rank head (selectedWord best) of
      Left earlier => FoundLeastWord (MkLeastCheckedWord head actual Here (cong isJust seen) (headPreferred earlier))
      Right later => FoundLeastWord (MkLeastCheckedWord (selectedWord best) (selectedWitness best)
        (There (enumerated best)) (actuallyChecked best) (tailPreferred later))
      where
        0 headPreferred : LexPriority rank head (selectedWord best) -> (ids : List Nat) -> Elem ids (head :: tail) ->
          isJust (check ids) = True -> LexPriority rank head ids
        headPreferred pref _ Here _ = lexReflexive rank head
        headPreferred pref ids (There member) yes = lexCompose pref (preferredAmongChecked best ids member yes)
        0 tailPreferred : LexPriority rank (selectedWord best) head -> (ids : List Nat) -> Elem ids (head :: tail) ->
          isJust (check ids) = True -> LexPriority rank (selectedWord best) ids
        tailPreferred pref _ Here _ = pref
        tailPreferred pref ids (There member) yes = preferredAmongChecked best ids member yes

||| Exhaustive deterministic guard-rechecked choice over the input occurrence
||| roster. Priority is support rank then ID. Unlike literal routes, the
||| search may reorient a key's whole lifetimes: the checked evaluator tests
||| the resulting release-before-reuse at each candidate source cut.
export
0 normalizeGuardChecked : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (initial : SystemState name key value world error) ->
  (edge : Nat -> Nat -> Bool) -> (rank : Nat -> Nat) -> (label : Nat -> Action name key value world error) ->
  (roster : List Nat) -> WordCheckSearch rank (GuardCheckedWord name key world error value ne ke initial edge label)
    (checkGuardCandidate ne ke initial edge label) (allOccurrenceOrders roster)
normalizeGuardChecked ne ke initial edge rank label roster = leastChecked rank
  (GuardCheckedWord name key world error value ne ke initial edge label)
  (checkGuardCandidate ne ke initial edge label) (allOccurrenceOrders roster)

||| The source can witness existence without affecting the selected word.
export
0 checkedChoiceFromOne : {rank : Nat -> Nat} -> {valid : List Nat -> Type} ->
  {check : (ids : List Nat) -> Maybe (valid ids)} -> (roster, witnessed : List Nat) ->
  Reorders roster witnessed -> isJust (check witnessed) = True ->
  WordCheckSearch rank valid check (allOccurrenceOrders roster) -> LeastCheckedWord rank valid check (allOccurrenceOrders roster)
checkedChoiceFromOne roster witnessed belongs checks (NoCheckedWord none) =
  void (none witnessed (occurrenceEnumerationCovers belongs) checks)
checkedChoiceFromOne roster witnessed belongs checks (FoundLeastWord best) = best

||| An enumeration's traversal order cannot change the chosen word, as long
||| as it offers exactly the same candidates and uses the same verifier.
export
0 checkedChoiceIndependentOfEnumeration : {rank : Nat -> Nat} -> {valid : List Nat -> Type} ->
  {check : (ids : List Nat) -> Maybe (valid ids)} -> {left, right : List (List Nat)} ->
  (bestL : LeastCheckedWord rank valid check left) -> (bestR : LeastCheckedWord rank valid check right) ->
  ((ids : List Nat) -> (Elem ids left -> Elem ids right, Elem ids right -> Elem ids left)) ->
  selectedWord bestL = selectedWord bestR
checkedChoiceIndependentOfEnumeration bestL bestR same = lexUnique
  (preferredAmongChecked bestL (selectedWord bestR) (snd (same (selectedWord bestR)) (enumerated bestR)) (actuallyChecked bestR))
  (preferredAmongChecked bestR (selectedWord bestL) (fst (same (selectedWord bestL)) (enumerated bestL)) (actuallyChecked bestL))

private
0 readMapped : {a, b : Type} -> {xs : List a} -> {y : b} ->
  (f : a -> b) -> Elem y (map f xs) -> (x : a ** (Elem x xs, f x = y))
readMapped f {xs = x :: _} Here = (x ** (Here, Refl))
readMapped f {xs = _ :: _} (There later) = case readMapped f later of
  (x ** (member, exact)) => (x ** (There member, exact))

private
0 splitMembership : {a : Type} -> {x : a} -> {right : List a} -> (left : List a) ->
  Elem x (left ++ right) -> Either (Elem x left) (Elem x right)
splitMembership [] member = Right member
splitMembership (_ :: tail) Here = Left Here
splitMembership (_ :: tail) (There later) = case splitMembership tail later of
  Left earlier => Left (There earlier)
  Right member => Right member

private
0 readInsertion : (node : Nat) -> (tail : List Nat) -> {order : List Nat} ->
  Elem order (insertChoices node tail) -> InsertOccurrence node tail order
readInsertion node [] Here = OccurrenceFirst
readInsertion node [] (There none) = void (uninhabited none)
readInsertion node (head :: tail) Here = OccurrenceFirst
readInsertion node (head :: tail) (There later) = case readMapped (head ::) later of
  (word ** (member, exact)) => replace {p = InsertOccurrence node (head :: tail)} exact
    (OccurrenceLater (readInsertion node tail member))

private
0 readExtensions : (node : Nat) -> (alternatives : List (List Nat)) -> {order : List Nat} ->
  Elem order (extendOccurrenceOrders node alternatives) ->
  (tail : List Nat ** (Elem tail alternatives, InsertOccurrence node tail order))
readExtensions node [] member = void (uninhabited member)
readExtensions node (head :: tail) member = case splitMembership (insertChoices node head) member of
  Left here => (head ** (Here, readInsertion node head here))
  Right later => case readExtensions node tail later of
    (word ** (inTail, inserted)) => (word ** (There inTail, inserted))

export
0 occurrenceEnumerationSound : (roster : List Nat) -> {order : List Nat} -> Elem order (allOccurrenceOrders roster) -> Reorders roster order
occurrenceEnumerationSound [] Here = EmptyReorder
occurrenceEnumerationSound [] (There none) = void (uninhabited none)
occurrenceEnumerationSound (node :: roster) member = case readExtensions node (allOccurrenceOrders roster) member of
  (tail ** (prior, inserted)) => InsertReorder (occurrenceEnumerationSound roster prior) inserted

||| Native completeness of the guard verifier: an actual source tape in the
||| input chronology supplies a successful attempt without hypothesizing that
||| the verifier succeeds. Neither source licenses nor independence are decided
||| by this function; those are proof transport obligations on the result.
export
0 guardCandidateAccepts : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {initial, end : SystemState name key value world error} ->
  (edge : Nat -> Nat -> Bool) -> (label : Nat -> Action name key value world error) -> (ids : List Nat) ->
  {trace : Transitions initial end} -> Chronology edge ids -> CanonicalWord ne ke (map label ids) trace ->
  TraceComponentsTotal ne ke trace -> quiet @{ne} @{ke} end = True -> noFailedFibers end = True ->
  isJust (checkGuardCandidate ne ke initial edge label ids) = True
guardCandidateAccepts ne ke edge label ids topo tape admitted quietEnd healthyEnd =
  case checkChronologyAccepts topo of
    (_ ** topoExact) => case checkCanonicalWordAccepts tape admitted of
      (_ ** nativeExact) => rewrite topoExact in rewrite nativeExact in rewrite quietEnd in rewrite healthyEnd in Refl

||| Once occurrence indexing authenticates a reached source tape, that tape
||| itself supplies inhabitation of the deterministic guard search. There is
||| no extra assumed `isJust` observation of the evaluator.
export
0 normalizeGuardFromSource : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {initial, end : SystemState name key value world error} ->
  (edge : Nat -> Nat -> Bool) -> (rank : Nat -> Nat) -> (label : Nat -> Action name key value world error) ->
  (roster, sourceWord : List Nat) -> {trace : Transitions initial end} ->
  Reorders roster sourceWord -> Chronology edge sourceWord -> CanonicalWord ne ke (map label sourceWord) trace ->
  TraceComponentsTotal ne ke trace -> quiet @{ne} @{ke} end = True -> noFailedFibers end = True ->
  LeastCheckedWord rank (GuardCheckedWord name key world error value ne ke initial edge label)
    (checkGuardCandidate ne ke initial edge label) (allOccurrenceOrders roster)
normalizeGuardFromSource ne ke edge rank label roster sourceWord enumerates topo tape admitted quietEnd healthyEnd =
  checkedChoiceFromOne roster sourceWord enumerates
    (guardCandidateAccepts ne ke edge label sourceWord topo tape admitted quietEnd healthyEnd)
    (normalizeGuardChecked ne ke initial edge rank label roster)
