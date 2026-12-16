module DGamma.CP5CanonicalInterleavingDecode

import DGamma.Coeffects
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardSearch
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

public export
classMember : {g, a : Type} -> (eq : DecEq g) -> (classify : a -> g) -> g -> a -> Bool
classMember eq classify group item = case decEq @{eq} (classify item) group of
  Yes _ => True
  No _ => False

public export
classWord : {g, a : Type} -> (eq : DecEq g) -> (classify : a -> g) -> g -> List a -> List a
classWord eq classify group = filter (classMember eq classify group)

private
0 classHits : {g, a : Type} -> (eq : DecEq g) -> (classify : a -> g) -> (group : g) -> (item : a) ->
  classify item = group -> classMember eq classify group item = True
classHits eq classify group item exact with (decEq @{eq} (classify item) group)
  classHits eq classify group item exact | Yes _ = Refl
  classHits eq classify group item exact | No absent = void (absent exact)

private
0 classMisses : {g, a : Type} -> (eq : DecEq g) -> (classify : a -> g) -> (group : g) -> (item : a) ->
  Not (classify item = group) -> classMember eq classify group item = False
classMisses eq classify group item absent with (decEq @{eq} (classify item) group)
  classMisses eq classify group item absent | No _ = Refl
  classMisses eq classify group item absent | Yes exact = void (absent exact)

private
0 classReflects : {g, a : Type} -> (eq : DecEq g) -> (classify : a -> g) -> (group : g) -> (item : a) ->
  classMember eq classify group item = True -> classify item = group
classReflects eq classify group item flag with (decEq @{eq} (classify item) group)
  classReflects eq classify group item flag | Yes exact = exact
  classReflects eq classify group item Refl | No _ impossible

private
0 classOtherwise : {g, a : Type} -> (eq : DecEq g) -> (classify : a -> g) -> (group : g) -> (item : a) ->
  classMember eq classify group item = False -> Not (classify item = group)
classOtherwise eq classify group item missed exact = absurd (trans (sym missed) (classHits eq classify group item exact))

||| Remove precisely the first unused ID in the indicated class. The
||| remainder has the same projection in every other class, regardless of
||| whether actions at distinct IDs are literally equal.
private
record PickedClassID {g : Type} (eq : DecEq g) (classify : Nat -> g) (group : g) (pool : List Nat) where
  constructor MkPickedClassID
  chosenClassID : Nat
  remainingIDs : List Nat
  0 exactClass : classify chosenClassID = group
  0 physicallyPicked : InsertOccurrence chosenClassID remainingIDs pool
  0 chosenFirst : classWord eq classify group pool = chosenClassID :: classWord eq classify group remainingIDs
  0 otherClassesUntouched : (other : g) -> Not (group = other) ->
    classWord eq classify other pool = classWord eq classify other remainingIDs

private
0 firstIDOfClass : {g : Type} -> (eq : DecEq g) -> (classify : Nat -> g) -> (group : g) -> (pool : List Nat) ->
  Either (classWord eq classify group pool = []) (PickedClassID eq classify group pool)
firstIDOfClass eq classify group [] = Left Refl
firstIDOfClass {g} eq classify group (head :: tail) = choose (classMember eq classify group head) Refl
  where
    0 extendOther : {remaining : List Nat} -> (other : g) -> Not (group = other) -> (seen : Bool) -> classMember eq classify other head = seen ->
      ((other : g) -> Not (group = other) -> classWord eq classify other tail = classWord eq classify other remaining) ->
      classWord eq classify other (head :: tail) = classWord eq classify other (head :: remaining)
    extendOther other distinct False same carry = rewrite same in carry other distinct
    extendOther other distinct True same carry = rewrite same in cong (head ::) (carry other distinct)

    0 choose : (seen : Bool) -> classMember eq classify group head = seen ->
      Either (classWord eq classify group (head :: tail) = []) (PickedClassID eq classify group (head :: tail))
    choose True yes = Right (MkPickedClassID head tail (classReflects eq classify group head yes) OccurrenceFirst
      (rewrite yes in Refl) (\other, distinct =>
        rewrite classMisses eq classify other head (\here => distinct (trans (sym (classReflects eq classify group head yes)) here)) in Refl))
    choose False no = case firstIDOfClass eq classify group tail of
      Left absent => Left (rewrite no in absent)
      Right (MkPickedClassID selected remaining exact picked first rest) =>
        Right (MkPickedClassID selected (head :: remaining) exact (OccurrenceLater picked)
          (rewrite no in first) (\other, distinct => extendOther other distinct (classMember eq classify other head) Refl rest))

private
0 embeddingKept : {i, x : Nat} -> {remaining, pool : List Nat} ->
  InsertOccurrence i remaining pool -> Elem x remaining -> Elem x pool
embeddingKept OccurrenceFirst member = There member
embeddingKept (OccurrenceLater _) Here = Here
embeddingKept (OccurrenceLater tail) (There later) = There (embeddingKept tail later)

private
0 embeddingRemoved : {i : Nat} -> {remaining, pool : List Nat} -> InsertOccurrence i remaining pool -> Elem i pool
embeddingRemoved OccurrenceFirst = Here
embeddingRemoved (OccurrenceLater rest) = There (embeddingRemoved rest)

private
0 embeddingReads : {i, x : Nat} -> {remaining, pool : List Nat} ->
  InsertOccurrence i remaining pool -> Elem x pool -> Either (x = i) (Elem x remaining)
embeddingReads OccurrenceFirst Here = Left Refl
embeddingReads OccurrenceFirst (There later) = Right later
embeddingReads (OccurrenceLater _) Here = Right Here
embeddingReads (OccurrenceLater rest) (There later) = case embeddingReads rest later of
  Left same => Left same
  Right present => Right (There present)

private
0 removalRetainsUnique : {i : Nat} -> {remaining, pool : List Nat} -> InsertOccurrence i remaining pool ->
  UniqueKeys pool -> (UniqueKeys remaining, Not (Elem i remaining))
removalRetainsUnique OccurrenceFirst (UniqueCons fresh remaining) = (remaining, fresh)
removalRetainsUnique (OccurrenceLater {head} tail) (UniqueCons fresh later) =
  case removalRetainsUnique tail later of
    (unique, absent) => (UniqueCons (\here => fresh (embeddingKept tail here)) unique,
      \there => exclusion tail fresh absent there)
  where
    0 exclusion : {x : Nat} -> {remaining, pool : List Nat} -> InsertOccurrence x remaining pool ->
      Not (Elem head pool) -> Not (Elem x remaining) -> Not (Elem x (head :: remaining))
    exclusion removed outer inner Here = outer (embeddingRemoved removed)
    exclusion removed outer inner (There found) = inner found

private
0 reinsertAtFront : {i : Nat} -> {rest, old, output : List Nat} ->
  InsertOccurrence i rest old -> SameVertices rest output -> SameVertices old (i :: output)
reinsertAtFront {i} removed cover x = (forward, backward x)
  where
    0 forward : Elem x old -> Elem x (i :: output)
    forward found = case embeddingReads removed found of
      Left same => replace {p = \n => Elem n (i :: output)} (sym same) Here
      Right remains => There (fst (cover x) remains)
    0 backward : (vertex : Nat) -> Elem vertex (i :: output) -> Elem vertex old
    backward _ Here = embeddingRemoved removed
    backward vertex (There later) = embeddingKept removed (snd (cover vertex) later)

private
0 leftOfCons : {a : Type} -> {x, y : a} -> {xs, ys : List a} -> x :: xs = y :: ys -> x = y
leftOfCons Refl = Refl

private
0 rightOfCons : {a : Type} -> {x, y : a} -> {xs, ys : List a} -> x :: xs = y :: ys -> xs = ys
rightOfCons Refl = Refl

private
0 consNotEmpty : {a : Type} -> {x : a} -> {xs : List a} -> Not (x :: xs = [])
consNotEmpty Refl impossible

||| Fully decoded labelled interleaving. The per-class projections also
||| identify how the decoder handles repeated indistinguishable labels.
public export
record DecodedInterleaving {g, a : Type} (eq : DecEq g) (classID : Nat -> g) (label : Nat -> a)
    (pool : List Nat) (physical : List a) where
  constructor MkDecodedInterleaving
  decodedIDs : List Nat
  0 decodedReorder : Reorders pool decodedIDs
  0 decodedLabels : map label decodedIDs = physical
  0 decodedClassOrder : (group : g) -> classWord eq classID group pool = classWord eq classID group decodedIDs

private
0 firstDecodedLabel : {g, a : Type} -> (eq : DecEq g) -> (classID : Nat -> g) -> (classAction : a -> g) ->
  (label : Nat -> a) -> (pool : List Nat) -> (head : a) -> (tail : List a) ->
  (pick : PickedClassID eq classID (classAction head) pool) ->
  map label (classWord eq classID (classAction head) pool) = classWord eq classAction (classAction head) (head :: tail) ->
  label (chosenClassID pick) = head
firstDecodedLabel eq classID classAction label pool head tail pick current = leftOfCons
  (trans (sym (cong (map label) (chosenFirst pick)))
    (trans current (rewrite classHits eq classAction (classAction head) head Refl in Refl)))

private
0 consumeClassProjection : {g, a : Type} -> (eq : DecEq g) -> (classID : Nat -> g) -> (classAction : a -> g) ->
  (label : Nat -> a) -> (pool : List Nat) -> (head : a) -> (tail : List a) ->
  (pick : PickedClassID eq classID (classAction head) pool) ->
  ((group : g) -> map label (classWord eq classID group pool) = classWord eq classAction group (head :: tail)) ->
  (group : g) -> map label (classWord eq classID group (remainingIDs pick)) = classWord eq classAction group tail
consumeClassProjection eq classID classAction label pool head tail pick exact group =
  remove (decEq @{eq} (classAction head) group)
  where
    0 remove : Dec (classAction head = group) ->
      map label (classWord eq classID group (remainingIDs pick)) = classWord eq classAction group tail
    remove (Yes same) = replace {p = \c => map label (classWord eq classID c (remainingIDs pick)) = classWord eq classAction c tail}
      same (rightOfCons (trans (sym (cong (map label) (chosenFirst pick)))
        (trans (exact (classAction head)) (rewrite classHits eq classAction (classAction head) head Refl in Refl))))
    remove (No distinct) = trans (sym (cong (map label) (otherClassesUntouched pick group distinct)))
      (trans (exact group) (rewrite classMisses eq classAction group head distinct in Refl))

private
0 prependClassOrder : {g : Type} -> (eq : DecEq g) -> (classID : Nat -> g) -> (group : g) ->
  (pool, suffix : List Nat) -> (pick : PickedClassID eq classID group pool) ->
  ((other : g) -> classWord eq classID other (remainingIDs pick) = classWord eq classID other suffix) ->
  (other : g) -> classWord eq classID other pool = classWord eq classID other (chosenClassID pick :: suffix)
prependClassOrder eq classID group pool suffix pick keeps other = move (decEq @{eq} group other)
  where
    0 move : Dec (group = other) -> classWord eq classID other pool = classWord eq classID other (chosenClassID pick :: suffix)
    move (Yes same) = replace {p = \c => classWord eq classID c pool = classWord eq classID c (chosenClassID pick :: suffix)}
      same (rewrite classHits eq classID group (chosenClassID pick) (exactClass pick) in
        trans (chosenFirst pick) (cong (chosenClassID pick ::) (keeps group)))
    move (No distinct) = rewrite classMisses eq classID other (chosenClassID pick)
      (\same => distinct (trans (sym (exactClass pick)) same)) in
      trans (otherClassesUntouched pick other distinct) (keeps other)

||| Complete interleaving decode from exhaustive class projections. The
||| physical word chooses the class; it never chooses among equal-labelled
||| IDs in that class. This consumes one native slot per step, exhausts the
||| ID domain, and preserves every fixed per-class order.
export
0 decodeClassInterleaving : {g, a : Type} -> (eq : DecEq g) -> (classID : Nat -> g) -> (classAction : a -> g) ->
  (label : Nat -> a) -> (pool : List Nat) -> UniqueKeys pool -> (physical : List a) ->
  ((group : g) -> map label (classWord eq classID group pool) = classWord eq classAction group physical) ->
  DecodedInterleaving eq classID label pool physical
decodeClassInterleaving eq classID classAction label [] _ [] exact = MkDecodedInterleaving [] EmptyReorder Refl (\_ => Refl)
decodeClassInterleaving eq classID classAction label (head :: tail) _ [] exact =
  void (consNotEmpty (trans (sym (cong (map label) firstVisible)) (exact (classID head))))
  where
    0 firstVisible : classWord eq classID (classID head) (head :: tail) = head :: classWord eq classID (classID head) tail
    firstVisible = rewrite classHits eq classID (classID head) head Refl in Refl
decodeClassInterleaving eq classID classAction label pool unique (head :: tail) exact =
  case firstIDOfClass eq classID (classAction head) pool of
    Left absent => void (consNotEmpty (sym (trans (sym (cong (map label) absent))
      (trans (exact (classAction head)) (rewrite classHits eq classAction (classAction head) head Refl in Refl)))))
    Right pick => case removalRetainsUnique (physicallyPicked pick) unique of
      (remainingUnique, fresh) =>
        case decodeClassInterleaving eq classID classAction label (remainingIDs pick) remainingUnique tail
          (consumeClassProjection eq classID classAction label pool head tail pick exact) of
          MkDecodedInterleaving suffix reordered decoded retained =>
            MkDecodedInterleaving (chosenClassID pick :: suffix)
              (reorderFromDistinctVertices pool (chosenClassID pick :: suffix) unique
                (UniqueCons (\seen => fresh (snd (reordersSameVertices reordered (chosenClassID pick)) seen))
                  (reordersUnique reordered remainingUnique))
                (reinsertAtFront (physicallyPicked pick) (reordersSameVertices reordered)))
              (cong2 (::) (firstDecodedLabel eq classID classAction label pool head tail pick (exact (classAction head))) decoded)
              (prependClassOrder eq classID (classAction head) pool suffix pick retained)
