module DGamma.CP5CanonicalGuardSearch

import DGamma.Calculus
import DGamma.Coeffects

import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor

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

private
0 insertedToFront : {node, x : Nat} -> {xs, ys : List Nat} -> InsertOccurrence node xs ys -> Elem x ys -> Elem x (node :: xs)
insertedToFront OccurrenceFirst member = member
insertedToFront (OccurrenceLater _) Here = There Here
insertedToFront (OccurrenceLater later) (There member) = case insertedToFront later member of
  Here => Here
  There inside => There (There inside)

private
0 frontToInserted : {node, x : Nat} -> {xs, ys : List Nat} -> InsertOccurrence node xs ys -> Elem x (node :: xs) -> Elem x ys
frontToInserted OccurrenceFirst member = member
frontToInserted (OccurrenceLater later) Here = There (frontToInserted later Here)
frontToInserted (OccurrenceLater _) (There Here) = Here
frontToInserted (OccurrenceLater later) (There (There inside)) = There (frontToInserted later (There inside))

||| Every admitted word covers exactly the occurrence IDs of its input pool.
export
0 reordersSameVertices : {pool, word : List Nat} -> Reorders pool word -> SameVertices pool word
reordersSameVertices EmptyReorder _ = (id, id)
reordersSameVertices {word} (InsertReorder {node} {pool} earlier placed) x = (forward {x}, backward {x})
  where
    0 forward : {x : Nat} -> Elem x (node :: pool) -> Elem x word
    forward Here = frontToInserted placed Here
    forward {x} (There within) = frontToInserted placed (There (fst (reordersSameVertices earlier x) within))

    0 backward : {x : Nat} -> Elem x word -> Elem x (node :: pool)
    backward {x} member = case insertedToFront placed member of
      Here => Here
      There within => There (snd (reordersSameVertices earlier x) within)

private
0 insertedUnique : {node : Nat} -> {xs, ys : List Nat} -> InsertOccurrence node xs ys -> UniqueKeys (node :: xs) -> UniqueKeys ys
insertedUnique OccurrenceFirst unique = unique
insertedUnique (OccurrenceLater {head} {right} later) (UniqueCons new (UniqueCons old tail)) =
  UniqueCons headFresh (insertedUnique later (UniqueCons (\seen => new (There seen)) tail))
  where
    0 headFresh : Not (Elem head right)
    headFresh member = case insertedToFront later member of
      Here => new Here
      There earlier => old earlier

export
0 reordersUnique : {pool, word : List Nat} -> Reorders pool word -> UniqueKeys pool -> UniqueKeys word
reordersUnique EmptyReorder _ = UniqueNil
reordersUnique (InsertReorder {node} earlier placed) (UniqueCons fresh following) = insertedUnique placed
  (UniqueCons (\member => fresh (snd (reordersSameVertices earlier node) member)) (reordersUnique earlier following))

private
0 removeOccurrence : (node : Nat) -> (word : List Nat) -> Elem node word -> UniqueKeys word ->
  (remaining : List Nat ** (InsertOccurrence node remaining word, UniqueKeys remaining, Not (Elem node remaining)))
removeOccurrence node (node :: rest) Here (UniqueCons fresh unique) = (rest ** (OccurrenceFirst, unique, fresh))
removeOccurrence node (head :: tail) (There present) (UniqueCons fresh unique) = case removeOccurrence node tail present unique of
  (rest ** (putBack, distinct, absent)) => (head :: rest ** (OccurrenceLater putBack,
    UniqueCons (\seen => fresh (frontToInserted putBack (There seen))) distinct,
    noNode head tail present absent fresh))
  where
    0 noNode : {wanted : Nat} -> (lead : Nat) -> (suffix : List Nat) -> {rest : List Nat} -> Elem wanted suffix -> Not (Elem wanted rest) ->
      Not (Elem lead suffix) -> Not (Elem wanted (lead :: rest))
    noNode lead suffix inSuffix absent forbid Here = forbid inSuffix
    noNode lead suffix inSuffix absent forbid (There later) = absent later

private
0 unequalConsMember : {node, x : Nat} -> {rest : List Nat} -> Not (node = x) -> Elem x (node :: rest) -> Elem x rest
unequalConsMember reject Here = void (reject Refl)
unequalConsMember _ (There later) = later

private
0 restSameVertices : {node : Nat} -> {xs, ys, remaining : List Nat} ->
  Not (Elem node xs) -> SameVertices (node :: xs) ys -> InsertOccurrence node remaining ys ->
  Not (Elem node remaining) -> SameVertices xs remaining
restSameVertices {node} fresh same placed absent x = (\member => unequalConsMember (different fresh member)
  (insertedToFront placed (fst (same x) (There member))),
  \member => unequalConsMember (different absent member)
    (snd (same x) (frontToInserted placed (There member))))
  where
    0 different : {list : List Nat} -> Not (Elem node list) -> Elem x list -> Not (node = x)
    different {list} unlisted member equal = unlisted (replace {p = \actor => Elem actor list} (sym equal) member)

||| Duplicate-free occurrence ID rosters have precisely the same permutation
||| space when they cover the same IDs. No decidable equality on action labels.
export
0 reorderFromDistinctVertices : (pool, word : List Nat) -> UniqueKeys pool -> UniqueKeys word ->
  SameVertices pool word -> Reorders pool word
reorderFromDistinctVertices [] [] _ _ same = EmptyReorder
reorderFromDistinctVertices [] (x :: _) _ _ same = void (uninhabited (snd (same x) Here))
reorderFromDistinctVertices (x :: rest) word (UniqueCons fresh unique) current same =
  case removeOccurrence x word (fst (same x) Here) current of
    (remaining ** (placed, distinct, absent)) => InsertReorder
      (reorderFromDistinctVertices rest remaining unique distinct (restSameVertices fresh same placed absent)) placed

private
0 sameVertexTrans : {xs, ys, zs : List Nat} -> SameVertices xs ys -> SameVertices ys zs -> SameVertices xs zs
sameVertexTrans forward later x = (fst (later x) . fst (forward x), snd (forward x) . snd (later x))

private
0 sameVertexSym : {xs, ys : List Nat} -> SameVertices xs ys -> SameVertices ys xs
sameVertexSym same x = (snd (same x), fst (same x))

private
0 coverageUnderSameIDs : (left, right : List Nat) -> UniqueKeys left -> UniqueKeys right -> SameVertices left right ->
  (word : List Nat) -> Elem word (allOccurrenceOrders left) -> Elem word (allOccurrenceOrders right)
coverageUnderSameIDs left right uniqueL uniqueR same word member = carry (occurrenceEnumerationSound left member)
  where
    0 carry : Reorders left word -> Elem word (allOccurrenceOrders right)
    carry read = occurrenceEnumerationCovers (reorderFromDistinctVertices right word uniqueR (reordersUnique read uniqueL)
      (sameVertexTrans (sameVertexSym same) (reordersSameVertices read)))

||| Stable support rank and fixed IDs suffice for a deterministic answer,
||| without requiring both sources to enumerate their shared IDs in the same
||| chronological order. Distinct IDs retain even repeated identical actions.
export
0 checkedChoiceIndependentOfDistinctRoster : {rank : Nat -> Nat} -> {valid : List Nat -> Type} ->
  {check : (ids : List Nat) -> Maybe (valid ids)} -> (left, right : List Nat) ->
  UniqueKeys left -> UniqueKeys right -> SameVertices left right ->
  (choiceL : LeastCheckedWord rank valid check (allOccurrenceOrders left)) ->
  (choiceR : LeastCheckedWord rank valid check (allOccurrenceOrders right)) -> selectedWord choiceL = selectedWord choiceR
checkedChoiceIndependentOfDistinctRoster left right uniqueL uniqueR same choiceL choiceR =
  checkedChoiceIndependentOfEnumeration choiceL choiceR
    (\word => (coverageUnderSameIDs left right uniqueL uniqueR same word,
      coverageUnderSameIDs right left uniqueR uniqueL (sameVertexSym same) word))

private
0 stripFreshHead : (head : Nat) -> (tail : List Nat) -> Not (Elem head tail) -> stripVertex head (head :: tail) = tail
stripFreshHead head tail absent with (decEq head head)
  stripFreshHead head tail absent | Yes _ = stripMissing head tail absent
  stripFreshHead head tail absent | No different = void (different Refl)

private
0 priorityIDsDistinct : {edge : Nat -> Nat -> Bool} -> {rank : Nat -> Nat} -> {pool, word : List Nat} ->
  PriorityOrder edge rank pool word -> UniqueKeys word
priorityIDsDistinct PriorityEnd = UniqueNil
priorityIDsDistinct {pool} (PriorityStep pick tail) = UniqueCons
  (\seen => remainingDistinct (bestID pick) pool (snd (priorityRoster tail (bestID pick)) seen)) (priorityIDsDistinct tail)

||| Greedy support priority is a lower bound for every chronology on the
||| same IDs. Native checking may reject that chronology, but never silently
||| picks a worse one when the lower bound is an admitted native tape.
private
0 priorityBeforeChronology : {edge : Nat -> Nat -> Bool} -> {rank : Nat -> Nat} -> {pool, first, other : List Nat} ->
  PriorityOrder edge rank pool first -> Chronology edge other -> UniqueKeys other ->
  SameVertices pool other -> LexPriority rank first other
priorityBeforeChronology PriorityEnd _ _ _ = EndPriority
priorityBeforeChronology (PriorityStep pick _) ChronologyEnd _ same =
  void (uninhabited (fst (same (bestID pick)) (bestListed pick)))
priorityBeforeChronology {edge} {rank} {pool} (PriorityStep {tail = rest} pick later)
  (ChronologyStep {first = wanted} {later = tail} ready doable) (UniqueCons fresh distinct) same =
  resolve (decEq (bestID pick) wanted)
  where
    0 resolve : Dec (bestID pick = wanted) -> LexPriority rank (bestID pick :: rest) (wanted :: tail)
    resolve (No different) = BetterPriorityHead different (bestPreferred pick wanted (snd (same wanted) Here)
      (\x, member => ready x (fst (same x) member)))
    resolve (Yes exact) = replace {p = \head => LexPriority rank (bestID pick :: rest) (head :: tail)} exact
      (SamePriorityHead (priorityBeforeChronology later doable distinct
        (replace {p = SameVertices (stripVertex (bestID pick) pool)} (stripFreshHead (bestID pick) tail absent)
          (stripSameVertices (bestID pick) pool (bestID pick :: tail)
            (replace {p = \head => SameVertices pool (head :: tail)} (sym exact) same)))))
      where
        0 absent : Not (Elem (bestID pick) tail)
        absent member = fresh (replace {p = \head => Elem head tail} exact member)

||| If the support-priority chronology rechecks, the exhaustive repair picks
||| exactly it. In particular any noninterleaved shape already obtained by
||| support priority survives unchanged; no interleaving is forced by search.
export
0 checkedPriorityWins : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial : SystemState name key value world error} ->
  {edge : Nat -> Nat -> Bool} -> {rank : Nat -> Nat} -> {label : Nat -> Action name key value world error} ->
  (roster, goal : List Nat) -> UniqueKeys roster -> PriorityOrder edge rank roster goal ->
  isJust (checkGuardCandidate ne ke initial edge label goal) = True ->
  (best : LeastCheckedWord rank (GuardCheckedWord name key world error value ne ke initial edge label)
    (checkGuardCandidate ne ke initial edge label) (allOccurrenceOrders roster)) -> selectedWord best = goal
checkedPriorityWins roster goal distinct greedy checks best = lexUnique
  (preferredAmongChecked best goal (occurrenceEnumerationCovers (reorderFromDistinctVertices roster goal distinct
    (priorityIDsDistinct greedy) (priorityRoster greedy))) checks)
  (against (occurrenceEnumerationSound roster (enumerated best)))
  where
    0 against : Reorders roster (selectedWord best) -> LexPriority rank goal (selectedWord best)
    against perm = priorityBeforeChronology greedy (chosenChronology (selectedWitness best))
      (reordersUnique perm distinct) (reordersSameVertices perm)

||| A strictly better complete chronology bypassed by the priority repair
||| has an actual failed verification. This alone does not classify the
||| failure as a release or scope blocker (other validation is in the check).
export
0 betterCandidateRefused : {rank : Nat -> Nat} -> {valid : List Nat -> Type} -> {check : (ids : List Nat) -> Maybe (valid ids)} ->
  {attempts : List (List Nat)} -> (best : LeastCheckedWord rank valid check attempts) ->
  (other : List Nat) -> Elem other attempts -> LexPriority rank other (selectedWord best) ->
  Not (other = selectedWord best) -> isJust (check other) = False
betterCandidateRefused {check} best other member earlier distinct with (isJust (check other)) proof verified
  betterCandidateRefused best other member earlier distinct | False = Refl
  betterCandidateRefused best other member earlier distinct | True =
    void (distinct (lexUnique earlier (preferredAmongChecked best other member verified)))

||| The stronger candidate predicate also checks real registration licenses
||| at each chosen source cut. A raw O-Insert/quiet endpoint is insufficient
||| to place a child outside its parent iterator's catalogued stage.
public export
record LicensedGuardWord (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (ne : DecEq name) (ke : DecEq key) (initial : SystemState name key value world error)
  (edge : Nat -> Nat -> Bool) (label : Nat -> Action name key value world error) (ids : List Nat) where
  constructor MkLicensedGuardWord
  nativeGuardWord : GuardCheckedWord name key world error value ne ke initial edge label ids
  0 nativeWordCursorSafety : cursorWordSafe (wordEvidence (checkedWordRun nativeGuardWord)) = True
  0 nativeWordDiscipline : RegistrationDiscipline protocol ne (certifiedTrace (wordExecution (checkedWordRun nativeGuardWord)))

public export
0 readWordCatalog : {name, key, world, error : Type} -> {value : key -> Type} -> {protocol : RegistrationProtocol key value world error} ->
  (label : Nat -> Action name key value world error) -> ((id : Nat) -> ActionCatalogEntries protocol (label id)) ->
  (ids : List Nat) -> WordCatalogEntries protocol (map label ids)
readWordCatalog label permits [] = ()
readWordCatalog label permits (head :: suffix) = (permits head, readWordCatalog label permits suffix)

export
0 checkLicensedGuardCandidate : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> (0 empty : bindings (registry initial) = []) ->
  (edge : Nat -> Nat -> Bool) -> (label : Nat -> Action name key value world error) ->
  (permits : (id : Nat) -> ActionCatalogEntries protocol (label id)) -> (ids : List Nat) ->
  Maybe (LicensedGuardWord name key world error value protocol ne ke initial edge label ids)
checkLicensedGuardCandidate ne ke protocol initial empty edge label permits ids =
  case checkGuardCandidate ne ke initial edge label ids of
    Nothing => Nothing
    Just native => case decEq (cursorWordSafe (wordEvidence (checkedWordRun native))) True of
      No _ => Nothing
      Yes safe => case checkWordDiscipline protocol (wordEvidence (checkedWordRun native)) empty (readWordCatalog label permits ids) of
        Nothing => Nothing
        Just actualDiscipline => Just (MkLicensedGuardWord native safe actualDiscipline)

||| Same deterministic finite minimization, now only over actually licensed
||| words. A no-result proof still concerns exactly this finite candidate
||| domain, not the existence of a canonical trace in a larger grammar.
export
0 normalizeLicensedGuardChecked : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> (0 empty : bindings (registry initial) = []) ->
  (edge : Nat -> Nat -> Bool) -> (rank : Nat -> Nat) -> (label : Nat -> Action name key value world error) ->
  (permits : (id : Nat) -> ActionCatalogEntries protocol (label id)) -> (roster : List Nat) ->
  WordCheckSearch rank (LicensedGuardWord name key world error value protocol ne ke initial edge label)
    (checkLicensedGuardCandidate ne ke protocol initial empty edge label permits) (allOccurrenceOrders roster)
normalizeLicensedGuardChecked ne ke protocol initial empty edge rank label permits roster = leastChecked rank
  (LicensedGuardWord name key world error value protocol ne ke initial edge label)
  (checkLicensedGuardCandidate ne ke protocol initial empty edge label permits) (allOccurrenceOrders roster)

||| The noninterleaved corollary for the licensed verifier: when the
||| support-priority order already has that shape and passes all native and
||| catalog checks, repaired search returns the very same word.
export
0 checkedLicensedPriorityWins : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial : SystemState name key value world error} -> {0 empty : bindings (registry initial) = []} ->
  {edge : Nat -> Nat -> Bool} -> {rank : Nat -> Nat} -> {label : Nat -> Action name key value world error} ->
  {permits : (id : Nat) -> ActionCatalogEntries protocol (label id)} ->
  (roster, goal : List Nat) -> UniqueKeys roster -> PriorityOrder edge rank roster goal ->
  isJust (checkLicensedGuardCandidate ne ke protocol initial empty edge label permits goal) = True ->
  (best : LeastCheckedWord rank (LicensedGuardWord name key world error value protocol ne ke initial edge label)
    (checkLicensedGuardCandidate ne ke protocol initial empty edge label permits) (allOccurrenceOrders roster)) -> selectedWord best = goal
checkedLicensedPriorityWins roster goal distinct greedy checks best = lexUnique
  (preferredAmongChecked best goal (occurrenceEnumerationCovers (reorderFromDistinctVertices roster goal distinct
    (priorityIDsDistinct greedy) (priorityRoster greedy))) checks)
  (against (occurrenceEnumerationSound roster (enumerated best)))
  where
    0 against : Reorders roster (selectedWord best) -> LexPriority rank goal (selectedWord best)
    against perm = priorityBeforeChronology greedy (chosenChronology (nativeGuardWord (selectedWitness best)))
      (reordersUnique perm distinct) (reordersSameVertices perm)

private
0 positiveBooleanDecision : (flag : Bool) -> flag = True -> (accepted : flag = True ** decEq flag True = Yes accepted)
positiveBooleanDecision False Refl impossible
positiveBooleanDecision True _ = (Refl ** Refl)

||| Native soundness at the source also remembers the exact replay tape and
||| word evidence, allowing the license recheck to use the same source cuts.
export
0 guardCheckReturnsSource : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {initial, end : SystemState name key value world error} ->
  (edge : Nat -> Nat -> Bool) -> (label : Nat -> Action name key value world error) -> (ids : List Nat) ->
  {trace : Transitions initial end} -> Chronology edge ids -> (word : CanonicalWord ne ke (map label ids) trace) ->
  TraceComponentsTotal ne ke trace -> quiet @{ne} @{ke} end = True -> noFailedFibers end = True ->
  (topo : Chronology edge ids ** admitted : TraceComponentsTotal ne ke trace **
    isQuiet : quiet @{ne} @{ke} end = True ** healthy : noFailedFibers end = True **
    checkGuardCandidate ne ke initial edge label ids = Just
      (MkGuardCheckedWord topo (MkCanonicalWordRun (MkCertifiedActionTrace end trace admitted) word) isQuiet healthy))
guardCheckReturnsSource ne ke {end} edge label ids topo word totality quietEnd healthyEnd =
  case checkChronologyAccepts topo of
    (checkedTopo ** topoExact) => case checkCanonicalWordAccepts word totality of
      (admitted ** nativeExact) => case positiveBooleanDecision (quiet @{ne} @{ke} end) quietEnd of
        (quietAccepted ** quietExact) => case positiveBooleanDecision (noFailedFibers end) healthyEnd of
          (healthAccepted ** healthExact) => (checkedTopo ** admitted ** quietAccepted ** healthAccepted **
            (rewrite topoExact in rewrite nativeExact in rewrite quietExact in rewrite healthExact in Refl))

||| Replay the authentic source as one justified attempt; its checked
||| original local licenses certify that the retiming verifier accepts it.
export
0 licensedCandidateAccepts : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, end : SystemState name key value world error} -> (0 empty : bindings (registry initial) = []) ->
  (edge : Nat -> Nat -> Bool) -> (label : Nat -> Action name key value world error) ->
  (permits : (id : Nat) -> ActionCatalogEntries protocol (label id)) -> (ids : List Nat) ->
  {trace : Transitions initial end} -> Chronology edge ids -> (word : CanonicalWord ne ke (map label ids) trace) ->
  TraceComponentsTotal ne ke trace -> quiet @{ne} @{ke} end = True -> noFailedFibers end = True ->
  cursorWordSafe word = True -> WordTagsApproved protocol word (readWordCatalog {protocol} label permits ids) ->
  isJust (checkLicensedGuardCandidate ne ke protocol initial empty edge label permits ids) = True
licensedCandidateAccepts ne ke protocol {initial} empty edge label permits ids topo word totality quietEnd healthyEnd safe approved =
  case guardCheckReturnsSource ne ke edge label ids topo word totality quietEnd healthyEnd of
    (_ ** _ ** _ ** _ ** guardExact) => case positiveBooleanDecision (cursorWordSafe word) safe of
      (_ ** cursorExact) => case positive (checkWordDiscipline protocol word empty (readWordCatalog {protocol} label permits ids))
        (checkWordDisciplineAccepts protocol word empty (readWordCatalog {protocol} label permits ids) safe approved) of
          (_ ** nativeExact) => rewrite guardExact in rewrite cursorExact in rewrite nativeExact in Refl
  where
    0 positive : {a : Type} -> (seen : Maybe a) -> isJust seen = True -> (value : a ** seen = Just value)
    positive Nothing Refl impossible
    positive (Just value) _ = (value ** Refl)

||| Once the reduced tape has been decoded into the common occurrence
||| chronology, its native evidence witnesses existence of a least licensed
||| candidate. This avoids an independent success premise on the evaluator.
export
0 normalizeLicensedFromSource : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, end : SystemState name key value world error} -> (0 empty : bindings (registry initial) = []) ->
  (edge : Nat -> Nat -> Bool) -> (rank : Nat -> Nat) -> (label : Nat -> Action name key value world error) ->
  (permits : (id : Nat) -> ActionCatalogEntries protocol (label id)) -> (roster, sourceWord : List Nat) ->
  {trace : Transitions initial end} -> Reorders roster sourceWord -> Chronology edge sourceWord ->
  (word : CanonicalWord ne ke (map label sourceWord) trace) -> TraceComponentsTotal ne ke trace ->
  quiet @{ne} @{ke} end = True -> noFailedFibers end = True -> cursorWordSafe word = True ->
  WordTagsApproved protocol word (readWordCatalog {protocol} label permits sourceWord) ->
  LeastCheckedWord rank (LicensedGuardWord name key world error value protocol ne ke initial edge label)
    (checkLicensedGuardCandidate ne ke protocol initial empty edge label permits) (allOccurrenceOrders roster)
normalizeLicensedFromSource ne ke protocol {initial} empty edge rank label permits roster sourceWord encodes topo word totality quietEnd healthyEnd safe approved =
  checkedChoiceFromOne roster sourceWord encodes
    (licensedCandidateAccepts ne ke protocol empty edge label permits sourceWord topo word totality quietEnd healthyEnd safe approved)
    (normalizeLicensedGuardChecked ne ke protocol initial empty edge rank label permits roster)

||| Numeric rank followed by the fixed ID is a total tie-break on complete
||| candidate words: two least accepted words on the same roster coincide.
export
0 leastCheckedIDsUnique : {rank : Nat -> Nat} -> {valid : List Nat -> Type} ->
  {check : (ids : List Nat) -> Maybe (valid ids)} -> {attempts : List (List Nat)} ->
  (left, right : LeastCheckedWord rank valid check attempts) -> selectedWord left = selectedWord right
leastCheckedIDsUnique left right = lexUnique
  (preferredAmongChecked left (selectedWord right) (enumerated right) (actuallyChecked right))
  (preferredAmongChecked right (selectedWord left) (enumerated left) (actuallyChecked left))

||| Native feasibility after forgetting the physical occurrence IDs. Its
||| action word and the corresponding finite catalogue are the only native
||| inputs; the abstract chronology check is kept separate.
public export
0 projectedNativeCheck : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> (0 empty : bindings (registry initial) = []) ->
  (actions : List (Action name key value world error)) -> WordCatalogEntries protocol actions -> Bool
projectedNativeCheck ne ke protocol initial empty actions catalog = case checkCanonicalWord ne ke initial actions of
  Nothing => False
  Just native => case decEq (quiet @{ne} @{ke} (certifiedFinal (wordExecution native))) True of
    No _ => False
    Yes _ => case decEq (noFailedFibers (certifiedFinal (wordExecution native))) True of
      No _ => False
      Yes _ => case decEq (cursorWordSafe (wordEvidence native)) True of
        No _ => False
        Yes _ => isJust (checkWordDiscipline protocol (wordEvidence native) empty catalog)

||| The actual verifier has no remaining dependence on physical IDs after
||| reading the fixed inputs. This is a factoring equation for the complete
||| native check, not a purported equivalence of two arbitrary checkers.
export
0 licensedCheckProjects : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> (0 empty : bindings (registry initial) = []) ->
  (edge : Nat -> Nat -> Bool) -> (label : Nat -> Action name key value world error) ->
  (permits : (id : Nat) -> ActionCatalogEntries protocol (label id)) -> (ids : List Nat) ->
  isJust (checkLicensedGuardCandidate ne ke protocol initial empty edge label permits ids) =
  (isJust (checkChronology edge ids) && projectedNativeCheck ne ke protocol initial empty (map label ids) (readWordCatalog {protocol} label permits ids))
licensedCheckProjects ne ke protocol initial empty edge label permits ids with (checkChronology edge ids)
  licensedCheckProjects ne ke protocol initial empty edge label permits ids | Nothing = Refl
  licensedCheckProjects ne ke protocol initial empty edge label permits ids | Just topo with (checkCanonicalWord ne ke initial (map label ids))
    licensedCheckProjects ne ke protocol initial empty edge label permits ids | Just topo | Nothing = Refl
    licensedCheckProjects ne ke protocol initial empty edge label permits ids | Just topo | Just native with (decEq (quiet @{ne} @{ke} (certifiedFinal (wordExecution native))) True)
      licensedCheckProjects ne ke protocol initial empty edge label permits ids | Just topo | Just native | No _ = Refl
      licensedCheckProjects ne ke protocol initial empty edge label permits ids | Just topo | Just native | Yes silent with (decEq (noFailedFibers (certifiedFinal (wordExecution native))) True)
        licensedCheckProjects ne ke protocol initial empty edge label permits ids | Just topo | Just native | Yes silent | No _ = Refl
        licensedCheckProjects ne ke protocol initial empty edge label permits ids | Just topo | Just native | Yes silent | Yes good with (decEq (cursorWordSafe (wordEvidence native)) True)
          licensedCheckProjects ne ke protocol initial empty edge label permits ids | Just topo | Just native | Yes silent | Yes good | No _ = Refl
          licensedCheckProjects ne ke protocol initial empty edge label permits ids | Just topo | Just native | Yes silent | Yes good | Yes safe with (checkWordDiscipline protocol (wordEvidence native) empty (readWordCatalog {protocol} label permits ids))
            licensedCheckProjects ne ke protocol initial empty edge label permits ids | Just topo | Just native | Yes silent | Yes good | Yes safe | Nothing = Refl
            licensedCheckProjects ne ke protocol initial empty edge label permits ids | Just topo | Just native | Yes silent | Yes good | Yes safe | Just license = Refl
