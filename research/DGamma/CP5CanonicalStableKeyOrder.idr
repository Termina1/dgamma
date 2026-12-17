module DGamma.CP5CanonicalStableKeyOrder

import DGamma.Coeffects
import DGamma.Effects
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalStableChoice
import DGamma.CP5CanonicalStableSlots
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Nat
import Data.Nat.Order.Properties
import Decidable.Equality

%default total
%unbound_implicits off

private
data KeyLT : List Nat -> List Nat -> Type where
  EmptyKeyFirst : {y : Nat} -> {ys : List Nat} -> KeyLT [] (y :: ys)
  KeyTailEarlier : {x : Nat} -> {xs, ys : List Nat} -> KeyLT xs ys -> KeyLT (x :: xs) (x :: ys)
  KeyHeadEarlier : {x, y : Nat} -> {xs, ys : List Nat} -> LT x y -> KeyLT (x :: xs) (y :: ys)

private
0 readKeyLT : (x, y : List Nat) -> lexKeyLess x y = True -> KeyLT x y
readKeyLT [] [] Refl impossible
readKeyLT [] (_ :: _) _ = EmptyKeyFirst
readKeyLT (_ :: _) [] Refl impossible
readKeyLT (x :: xs) (y :: ys) seen with (decEq x y)
  readKeyLT (x :: xs) (x :: ys) seen | Yes Refl = KeyTailEarlier (readKeyLT xs ys seen)
  readKeyLT (x :: xs) (y :: ys) seen | No distinct = KeyHeadEarlier (lteIsLTE (S x) y seen)

private
0 writeKeyLT : {x, y : List Nat} -> KeyLT x y -> lexKeyLess x y = True
writeKeyLT EmptyKeyFirst = Refl
writeKeyLT (KeyTailEarlier {x} earlier) with (decEq x x)
  writeKeyLT (KeyTailEarlier {x} earlier) | Yes _ = writeKeyLT earlier
  writeKeyLT (KeyTailEarlier {x} earlier) | No distinct = void (distinct Refl)
writeKeyLT (KeyHeadEarlier {x} {y} earlier) with (decEq x y)
  writeKeyLT (KeyHeadEarlier {x} {y = x} earlier) | Yes Refl = void (succNotLTEpred earlier)
  writeKeyLT (KeyHeadEarlier {x} {y} earlier) | No _ = LteIslte (S x) y earlier

private
0 keyLTTrans : {x, y, z : List Nat} -> KeyLT x y -> KeyLT y z -> KeyLT x z
keyLTTrans EmptyKeyFirst (KeyTailEarlier _) = EmptyKeyFirst
keyLTTrans EmptyKeyFirst (KeyHeadEarlier _) = EmptyKeyFirst
keyLTTrans (KeyTailEarlier a) (KeyTailEarlier b) = KeyTailEarlier (keyLTTrans a b)
keyLTTrans (KeyTailEarlier _) (KeyHeadEarlier b) = KeyHeadEarlier b
keyLTTrans (KeyHeadEarlier a) (KeyTailEarlier _) = KeyHeadEarlier a
keyLTTrans (KeyHeadEarlier a) (KeyHeadEarlier b) = KeyHeadEarlier (transitive a (lteSuccLeft b))

private
0 keyLTNotSelf : {x : List Nat} -> Not (KeyLT x x)
keyLTNotSelf (KeyTailEarlier earlier) = keyLTNotSelf earlier
keyLTNotSelf (KeyHeadEarlier smaller) = succNotLTEpred smaller

private
0 keyLTSelfFalse : (x : List Nat) -> lexKeyLess x x = False
keyLTSelfFalse x with (lexKeyLess x x) proof seen
  keyLTSelfFalse x | False = Refl
  keyLTSelfFalse x | True = void (keyLTNotSelf (readKeyLT x x seen))

private
0 keyLTCompare : (x, y : List Nat) -> Either (x = y) (Either (KeyLT x y) (KeyLT y x))
keyLTCompare [] [] = Left Refl
keyLTCompare [] (_ :: _) = Right (Left EmptyKeyFirst)
keyLTCompare (_ :: _) [] = Right (Right EmptyKeyFirst)
keyLTCompare (x :: xs) (y :: ys) with (decEq x y)
  keyLTCompare (x :: xs) (x :: ys) | Yes Refl = case keyLTCompare xs ys of
    Left same => Left (cong (x ::) same)
    Right (Left before) => Right (Left (KeyTailEarlier before))
    Right (Right after) => Right (Right (KeyTailEarlier after))
  keyLTCompare (x :: xs) (y :: ys) | No distinct = case isLT x y of
    Yes before => Right (Left (KeyHeadEarlier before))
    No notBefore => case isLT y x of
      Yes after => Right (Right (KeyHeadEarlier after))
      No notAfter => void (distinct (antisymmetric (notLTImpliesGTE notAfter) (notLTImpliesGTE notBefore)))

private
0 filterLengthMonotone : {a : Type} -> (test, wider : a -> Bool) -> (xs : List a) ->
  ((item : a) -> test item = True -> wider item = True) -> LTE (length (filter test xs)) (length (filter wider xs))
filterLengthMonotone test wider [] subset = LTEZero
filterLengthMonotone test wider (x :: xs) subset with (test x) proof holds
  filterLengthMonotone test wider (x :: xs) subset | True = rewrite subset x holds in LTESucc (filterLengthMonotone test wider xs subset)
  filterLengthMonotone test wider (x :: xs) subset | False with (wider x)
    filterLengthMonotone test wider (x :: xs) subset | False | True = lteSuccRight (filterLengthMonotone test wider xs subset)
    filterLengthMonotone test wider (x :: xs) subset | False | False = filterLengthMonotone test wider xs subset

private
0 filterLengthProper : {a : Type} -> (test, wider : a -> Bool) -> (xs : List a) ->
  ((item : a) -> test item = True -> wider item = True) ->
  (witness : a) -> Elem witness xs -> test witness = False -> wider witness = True ->
  LT (length (filter test xs)) (length (filter wider xs))
filterLengthProper test wider [] subset witness none loss gain = void (uninhabited none)
filterLengthProper test wider (witness :: xs) subset witness Here loss gain =
  rewrite loss in rewrite gain in LTESucc (filterLengthMonotone test wider xs subset)
filterLengthProper test wider (x :: xs) subset witness (There later) loss gain with (test x) proof holds
  filterLengthProper test wider (x :: xs) subset witness (There later) loss gain | True =
    rewrite subset x holds in LTESucc (filterLengthProper test wider xs subset witness later loss gain)
  filterLengthProper test wider (x :: xs) subset witness (There later) loss gain | False with (wider x)
    filterLengthProper test wider (x :: xs) subset witness (There later) loss gain | False | True =
      lteSuccRight (filterLengthProper test wider xs subset witness later loss gain)
    filterLengthProper test wider (x :: xs) subset witness (There later) loss gain | False | False =
      filterLengthProper test wider xs subset witness later loss gain

private
0 stableKeyOrdinalStrict : (keys : List (List Nat)) -> (x, y : List Nat) -> Elem x keys ->
  KeyLT x y -> LT (stableKeyOrdinal keys x) (stableKeyOrdinal keys y)
stableKeyOrdinalStrict keys x y member earlier = filterLengthProper (\key => lexKeyLess key x) (\key => lexKeyLess key y) keys
  (\item, before => writeKeyLT (keyLTTrans (readKeyLT item x before) earlier)) x member (keyLTSelfFalse x) (writeKeyLT earlier)

||| Numeric ranks cannot accidentally tie on two different semantic keys
||| appearing in the input multiset. The search's physical-ID fallback is
||| relevant only if semantic key construction has not distinguished a slot.
export
0 stableOrdinalKeyInjective : (keys : List (List Nat)) -> (x, y : List Nat) -> Elem x keys -> Elem y keys ->
  stableKeyOrdinal keys x = stableKeyOrdinal keys y -> x = y
stableOrdinalKeyInjective keys x y atX atY equal = case keyLTCompare x y of
  Left same => same
  Right (Left sooner) => void (succNotLTEpred (replace {p = LTE (S (stableKeyOrdinal keys x))} (sym equal)
    (stableKeyOrdinalStrict keys x y atX sooner)))
  Right (Right later) => void (succNotLTEpred (replace {p = LTE (S (stableKeyOrdinal keys y))} equal
    (stableKeyOrdinalStrict keys y x atY later)))

private
0 filterLengthSwap : {a : Type} -> (test : a -> Bool) -> {xs, ys : List a} -> AdjacentSwap xs ys ->
  length (filter test xs) = length (filter test ys)
filterLengthSwap test {xs = x :: y :: rest} SwapHere with (test x) proof seenX
  filterLengthSwap test {xs = x :: y :: rest} SwapHere | False with (test y) proof seenY
    filterLengthSwap test {xs = x :: y :: rest} SwapHere | False | False = rewrite seenX in Refl
    filterLengthSwap test {xs = x :: y :: rest} SwapHere | False | True = rewrite seenX in Refl
  filterLengthSwap test {xs = x :: y :: rest} SwapHere | True with (test y) proof seenY
    filterLengthSwap test {xs = x :: y :: rest} SwapHere | True | False = rewrite seenX in Refl
    filterLengthSwap test {xs = x :: y :: rest} SwapHere | True | True = rewrite seenX in Refl
filterLengthSwap test {xs = x :: xs} (SwapThere step) with (test x)
  filterLengthSwap test {xs = x :: xs} (SwapThere step) | False = filterLengthSwap test step
  filterLengthSwap test {xs = x :: xs} (SwapThere step) | True = cong S (filterLengthSwap test step)

||| Native enumeration order of the key multiset is irrelevant, including
||| when identical labels have multiple class copies in that multiset.
export
0 stableKeyOrdinalIgnoresPresentation : {left, right : List (List Nat)} -> (key : List Nat) ->
  Permutation left right -> stableKeyOrdinal left key = stableKeyOrdinal right key
stableKeyOrdinalIgnoresPresentation key PermutationDone = Refl
stableKeyOrdinalIgnoresPresentation key (PermutationStep step rest) =
  trans (filterLengthSwap (\row => lexKeyLess row key) step) (stableKeyOrdinalIgnoresPresentation key rest)

private
0 numberedKey : (keys : List (List Nat)) -> (i : Nat) -> Elem i (numberSlots 0 (length keys)) ->
  (key : List Nat ** (Elem key keys, priorityKeyAt keys i = Just key))
numberedKey [] i none = void (uninhabited none)
numberedKey (head :: rest) Z member = (head ** (Here, Refl))
numberedKey (head :: rest) (S i) (There later) = case numberedKey rest i (lower 0 (length rest) i later) of
  (key ** (member, exact)) => (key ** (There member, exact))
  where
    0 lower : (start, count, i : Nat) -> Elem (S i) (numberSlots (S start) count) -> Elem i (numberSlots start count)
    lower start Z i none = void (uninhabited none)
    lower start (S n) start Here = Here
    lower start (S n) i (There later) = There (lower (S start) n i later)

private
0 sameKeySamePosition : (keys : List (List Nat)) -> UniqueKeys keys -> (key : List Nat) -> (i, j : Nat) ->
  priorityKeyAt keys i = Just key -> priorityKeyAt keys j = Just key -> i = j
sameKeySamePosition [] _ key i j Refl _ impossible
sameKeySamePosition (head :: rest) unique key Z Z atI atJ = Refl
sameKeySamePosition (head :: rest) (UniqueCons fresh unique) key Z (S j) atI atJ =
  void (fresh (replace {p = \seen => Elem seen rest} (sym (justInjective atI)) (found rest j atJ)))
  where
    0 found : (xs : List (List Nat)) -> (i : Nat) -> priorityKeyAt xs i = Just key -> Elem key xs
    found [] _ Refl impossible
    found (headKey :: tail) Z exact = replace {p = \seen => Elem seen (headKey :: tail)} (justInjective exact) Here
    found (_ :: tail) (S i) exact = There (found tail i exact)
sameKeySamePosition (head :: rest) (UniqueCons fresh unique) key (S i) Z atI atJ =
  void (fresh (replace {p = \seen => Elem seen rest} (sym (justInjective atJ)) (found rest i atI)))
  where
    0 found : (xs : List (List Nat)) -> (i : Nat) -> priorityKeyAt xs i = Just key -> Elem key xs
    found [] _ Refl impossible
    found (headKey :: tail) Z exact = replace {p = \seen => Elem seen (headKey :: tail)} (justInjective exact) Here
    found (_ :: tail) (S i) exact = There (found tail i exact)
sameKeySamePosition (_ :: later) (UniqueCons _ unique) key (S i) (S j) atI atJ = cong S (sameKeySamePosition later unique key i j atI atJ)

export
0 stableSlotPriorityInjective : (keys : List (List Nat)) -> UniqueKeys keys -> (i, j : Nat) ->
  Elem i (numberSlots 0 (length keys)) -> Elem j (numberSlots 0 (length keys)) ->
  stableSlotPriority keys i = stableSlotPriority keys j -> i = j
stableSlotPriorityInjective keys unique i j pi pj same = case (numberedKey keys i pi, numberedKey keys j pj) of
  ((left ** (pl, exactL)), (right ** (pr, exactR))) => sameKeySamePosition keys unique left i j exactL
    (trans exactR (cong Just (sym (stableOrdinalKeyInjective keys left right pl pr
      (trans (sym (cong (maybe 0 (stableKeyOrdinal keys)) exactL))
        (trans same (cong (maybe 0 (stableKeyOrdinal keys)) exactR)))))))

private
findPhysicalID : (rank : Nat -> Nat) -> (wanted : Nat) -> List Nat -> Nat
findPhysicalID rank wanted [] = 0
findPhysicalID rank wanted (first :: rest) = case decEq (rank first) wanted of
  Yes _ => first
  No _ => findPhysicalID rank wanted rest

private
0 findPhysicalIDExact : (rank : Nat -> Nat) -> (ids : List Nat) ->
  ((i, j : Nat) -> Elem i ids -> Elem j ids -> rank i = rank j -> i = j) ->
  (i : Nat) -> Elem i ids -> findPhysicalID rank (rank i) ids = i
findPhysicalIDExact rank [] inject i none = void (uninhabited none)
findPhysicalIDExact rank (first :: rest) inject i member with (decEq (rank first) (rank i))
  findPhysicalIDExact rank (first :: rest) inject i member | Yes same = inject first i Here member same
  findPhysicalIDExact rank (i :: rest) inject i Here | No reject = void (reject Refl)
  findPhysicalIDExact rank (first :: rest) inject i (There later) | No _ =
    findPhysicalIDExact rank rest (\a, b, pa, pb => inject a b (There pa) (There pb)) i later

public export
0 decodeStableSlotID : List (List Nat) -> Nat -> Nat
decodeStableSlotID keys wanted = findPhysicalID (stableSlotPriority keys) wanted (numberSlots 0 (length keys))

||| A distinct list of occurrence keys gives a real finite bijection from
||| the verifier's physical IDs to the canonical numeric priority IDs.
export
0 priorityIDsPresentStableKeys : (keys : List (List Nat)) -> UniqueKeys keys ->
  StableIDPresentation (numberSlots 0 (length keys)) (stableSlotPriority keys) (decodeStableSlotID keys)
priorityIDsPresentStableKeys keys distinct = MkStableIDPresentation
  (findPhysicalIDExact (stableSlotPriority keys) (numberSlots 0 (length keys)) (stableSlotPriorityInjective keys distinct))

private
0 keyPosition : (keys : List (List Nat)) -> {key : List Nat} -> Elem key keys ->
  (i : Nat ** (Elem i (numberSlots 0 (length keys)), priorityKeyAt keys i = Just key))
keyPosition [] none = void (uninhabited none)
keyPosition (_ :: _) Here = (Z ** (Here, Refl))
keyPosition (_ :: rest) (There later) = case keyPosition rest later of
  (i ** (member, read)) => (S i ** (There (raise 0 (length rest) i member), read))
  where
    0 raise : (start, count, i : Nat) -> Elem i (numberSlots start count) -> Elem (S i) (numberSlots (S start) count)
    raise start Z i none = void (uninhabited none)
    raise start (S n) start Here = Here
    raise start (S n) i (There rest) = There (raise (S start) n i rest)

private
0 imageID : (f : Nat -> Nat) -> {ids : List Nat} -> {n : Nat} -> Elem n (map f ids) ->
  (i : Nat ** (Elem i ids, f i = n))
imageID f {ids = []} none = void (uninhabited none)
imageID f {ids = first :: later} Here = (first ** (Here, Refl))
imageID f {ids = _ :: later} (There member) = case imageID f member of
  (i ** (position, exact)) => (i ** (There position, exact))

private
0 mapIn : {a, b : Type} -> (f : a -> b) -> {x : a} -> {xs : List a} -> Elem x xs -> Elem (f x) (map f xs)
mapIn f Here = Here
mapIn f (There later) = There (mapIn f later)

private
0 swapMembers : {a : Type} -> {item : a} -> {xs, ys : List a} -> AdjacentSwap xs ys -> (Elem item xs -> Elem item ys, Elem item ys -> Elem item xs)
swapMembers SwapHere = (exchange, exchange)
  where
    0 exchange : {x, y : a} -> {tail : List a} -> Elem item (x :: y :: tail) -> Elem item (y :: x :: tail)
    exchange Here = There Here
    exchange (There Here) = Here
    exchange (There (There later)) = There (There later)
swapMembers (SwapThere step) = (headAround (fst (swapMembers step)), headAround (snd (swapMembers step)))
  where
    0 headAround : {head : a} -> {xs, ys : List a} -> (Elem item xs -> Elem item ys) -> Elem item (head :: xs) -> Elem item (head :: ys)
    headAround f Here = Here
    headAround f (There later) = There (f later)

private
0 permMembers : {a : Type} -> {item : a} -> {xs, ys : List a} -> Permutation xs ys -> (Elem item xs -> Elem item ys, Elem item ys -> Elem item xs)
permMembers PermutationDone = (id, id)
permMembers (PermutationStep turn later) = (fst (permMembers later) . fst (swapMembers turn), snd (swapMembers turn) . snd (permMembers later))

||| A permutation of complete semantic occurrence keys gives identical
||| stable ID domains, independently of their physical presentation.
export
0 stableAlphabetsFromKeyPermutation : (left, right : List (List Nat)) -> Permutation left right ->
  SameVertices (map (stableSlotPriority left) (numberSlots 0 (length left)))
               (map (stableSlotPriority right) (numberSlots 0 (length right)))
stableAlphabetsFromKeyPermutation left right perm n = (image left right rights forth, image right left lefts back)
  where
    0 rights : (key : List Nat) -> stableKeyOrdinal left key = stableKeyOrdinal right key
    rights key = stableKeyOrdinalIgnoresPresentation key perm

    0 lefts : (key : List Nat) -> stableKeyOrdinal right key = stableKeyOrdinal left key
    lefts key = sym (rights key)

    0 forth : (key : List Nat) -> Elem key left -> Elem key right
    forth key = fst (permMembers perm)

    0 back : (key : List Nat) -> Elem key right -> Elem key left
    back key = snd (permMembers perm)

    0 image : (xs, ys : List (List Nat)) -> ((key : List Nat) -> stableKeyOrdinal xs key = stableKeyOrdinal ys key) ->
      ((key : List Nat) -> Elem key xs -> Elem key ys) ->
      Elem n (map (stableSlotPriority xs) (numberSlots 0 (length xs))) ->
      Elem n (map (stableSlotPriority ys) (numberSlots 0 (length ys)))
    image xs ys equal withMember member = case imageID (stableSlotPriority xs) member of
      (i ** (position, atI)) => case numberedKey xs i position of
        (key ** (inLeft, readX)) => case keyPosition ys (withMember key inLeft) of
          (j ** (inside, readY)) => replace {p = \index => Elem index (map (stableSlotPriority ys) (numberSlots 0 (length ys)))}
            (trans (cong (maybe 0 (stableKeyOrdinal ys)) readY) (trans (sym (equal key))
              (trans (sym (cong (maybe 0 (stableKeyOrdinal xs)) readX)) atI)))
            (mapIn (stableSlotPriority ys) inside)
