module DGamma.CP5CanonicalStableClassPermutation

import DGamma.CP5CanonicalPhysicalClasses
import DGamma.CP5CanonicalStableSlots
import DGamma.Effects
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

private
0 readClassCopiesYes : {name : Type} -> (ne : DecEq name) -> (wanted, head : DecodeClass name) ->
  (later : List (DecodeClass name)) -> (yes : wanted = head) -> decEq @{classEquality @{ne}} wanted head = Yes yes ->
  seenClassCopies ne wanted (head :: later) = S (seenClassCopies ne wanted later)
readClassCopiesYes ne wanted head later yes exact = rewrite exact in Refl

private
0 readClassCopiesNo : {name : Type} -> (ne : DecEq name) -> (wanted, head : DecodeClass name) ->
  (later : List (DecodeClass name)) -> (no : Not (wanted = head)) -> decEq @{classEquality @{ne}} wanted head = No no ->
  seenClassCopies ne wanted (head :: later) = seenClassCopies ne wanted later
readClassCopiesNo ne wanted head later no exact = rewrite exact in Refl

private
0 copiesAfterTwo : {name : Type} -> (ne : DecEq name) -> (wanted, x, y : DecodeClass name) -> (seen : List (DecodeClass name)) ->
  seenClassCopies ne wanted (x :: y :: seen) = seenClassCopies ne wanted (y :: x :: seen)
copiesAfterTwo {name} ne wanted x y seen = decide (decEq @{classEquality @{ne}} wanted x) Refl (decEq @{classEquality @{ne}} wanted y) Refl
  where
    0 decide : (dx : Dec (wanted = x)) -> decEq @{classEquality @{ne}} wanted x = dx ->
      (dy : Dec (wanted = y)) -> decEq @{classEquality @{ne}} wanted y = dy ->
      seenClassCopies ne wanted (x :: y :: seen) = seenClassCopies ne wanted (y :: x :: seen)
    decide (Yes exactX) px (Yes exactY) py = trans (readClassCopiesYes ne wanted x (y :: seen) exactX px)
      (trans (cong S (readClassCopiesYes ne wanted y seen exactY py)) (sym (trans (readClassCopiesYes ne wanted y (x :: seen) exactY py)
        (cong S (readClassCopiesYes ne wanted x seen exactX px)))))
    decide (Yes exactX) px (No noY) py = trans (readClassCopiesYes ne wanted x (y :: seen) exactX px)
      (trans (cong S (readClassCopiesNo ne wanted y seen noY py)) (sym (trans (readClassCopiesNo ne wanted y (x :: seen) noY py)
        (readClassCopiesYes ne wanted x seen exactX px))))
    decide (No noX) px (Yes exactY) py = trans (readClassCopiesNo ne wanted x (y :: seen) noX px)
      (trans (readClassCopiesYes ne wanted y seen exactY py) (sym (trans (readClassCopiesYes ne wanted y (x :: seen) exactY py)
        (cong S (readClassCopiesNo ne wanted x seen noX px)))))
    decide (No noX) px (No noY) py = trans (readClassCopiesNo ne wanted x (y :: seen) noX px)
      (trans (readClassCopiesNo ne wanted y seen noY py) (sym (trans (readClassCopiesNo ne wanted y (x :: seen) noY py)
        (readClassCopiesNo ne wanted x seen noX px))))

private
0 copiesOtherClass : {name : Type} -> (ne : DecEq name) -> (want, head : DecodeClass name) -> (seen : List (DecodeClass name)) ->
  Not (want = head) -> seenClassCopies ne want (head :: seen) = seenClassCopies ne want seen
copiesOtherClass ne want head seen distinct with (decEq @{classEquality @{ne}} want head)
  copiesOtherClass ne want head seen distinct | Yes same = void (distinct same)
  copiesOtherClass ne want head seen distinct | No _ = Refl

private
0 equalCountStates : {name : Type} -> (ne : DecEq name) -> (prefixOf : DecodeClass name -> List Nat) ->
  (pastL, pastR, remaining : List (DecodeClass name)) ->
  ((wanted : DecodeClass name) -> seenClassCopies ne wanted pastL = seenClassCopies ne wanted pastR) ->
  stableKeysByClass ne prefixOf pastL remaining = stableKeysByClass ne prefixOf pastR remaining
equalCountStates ne prefixOf pastL pastR [] same = Refl
equalCountStates ne prefixOf pastL pastR (class :: rest) same = cong2 (::)
  (cong (\count => prefixOf class ++ [count]) (same class))
  (equalCountStates ne prefixOf (class :: pastL) (class :: pastR) rest next)
  where
    0 next : (wanted : DecodeClass name) ->
      seenClassCopies ne wanted (class :: pastL) = seenClassCopies ne wanted (class :: pastR)
    next wanted with (decEq @{classEquality @{ne}} wanted class)
      next wanted | Yes _ = cong S (same wanted)
      next wanted | No _ = same wanted

private
0 swapClassKeys : {name : Type} -> (ne : DecEq name) -> (prefixOf : DecodeClass name -> List Nat) ->
  (seen : List (DecodeClass name)) -> {left, right : List (DecodeClass name)} -> AdjacentSwap left right ->
  Permutation (stableKeysByClass ne prefixOf seen left) (stableKeysByClass ne prefixOf seen right)
swapClassKeys {name} ne prefixOf seen {left = x :: y :: rest} SwapHere = choose y (decEq @{classEquality @{ne}} x y)
  where
    0 choose : (other : DecodeClass name) -> Dec (x = other) ->
      Permutation (stableKeysByClass ne prefixOf seen (x :: other :: rest)) (stableKeysByClass ne prefixOf seen (other :: x :: rest))
    choose _ (Yes Refl) = PermutationDone
    choose other (No different) = PermutationStep SwapHere (replace {p = \tail => Permutation
      ((prefixOf other ++ [seenClassCopies ne other (x :: seen)]) :: (prefixOf x ++ [seenClassCopies ne x seen]) :: stableKeysByClass ne prefixOf (other :: x :: seen) rest) tail}
      (cong2 (::) (cong (\n => prefixOf other ++ [n]) (copiesOtherClass ne other x seen (\same => different (sym same))))
        (cong2 (::) (cong (\n => prefixOf x ++ [n]) (sym (copiesOtherClass ne x other seen different)))
          (equalCountStates ne prefixOf (other :: x :: seen) (x :: other :: seen) rest (\a => copiesAfterTwo ne a other x seen)))) PermutationDone)
swapClassKeys ne prefixOf seen {left = head :: _} (SwapThere later) =
  liftPermutation (prefixOf head ++ [seenClassCopies ne head seen]) (swapClassKeys ne prefixOf (head :: seen) later)

||| Administrative ordering of independent input/activation classes cannot
||| reorder or collapse their local copy IDs. The semantic key multiset
||| commutes with every permutation of the native class presentation.
export
0 stableKeysFollowClasses : {name : Type} -> (ne : DecEq name) -> (prefixOf : DecodeClass name -> List Nat) ->
  (seen : List (DecodeClass name)) -> {left, right : List (DecodeClass name)} -> Permutation left right ->
  Permutation (stableKeysByClass ne prefixOf seen left) (stableKeysByClass ne prefixOf seen right)
stableKeysFollowClasses ne prefixOf seen PermutationDone = PermutationDone
stableKeysFollowClasses ne prefixOf seen (PermutationStep turn later) = permutationCompose
  (swapClassKeys ne prefixOf seen turn) (stableKeysFollowClasses ne prefixOf seen later)

private
0 renamedCopyCount : {nameA, nameB : Type} -> (eqA : DecEq nameA) -> (eqB : DecEq nameB) ->
  (rename : DecodeClass nameA -> DecodeClass nameB) ->
  ((a, b : DecodeClass nameA) -> rename a = rename b -> a = b) ->
  (wanted : DecodeClass nameA) -> (seen : List (DecodeClass nameA)) ->
  seenClassCopies eqA wanted seen = seenClassCopies eqB (rename wanted) (map rename seen)
renamedCopyCount eqA eqB rename inject wanted [] = Refl
renamedCopyCount eqA eqB rename inject wanted (head :: rest) with (decEq @{classEquality @{eqA}} wanted head)
  renamedCopyCount eqA eqB rename inject wanted (wanted :: rest) | Yes Refl with (decEq @{classEquality @{eqB}} (rename wanted) (rename wanted))
    renamedCopyCount eqA eqB rename inject wanted (wanted :: rest) | Yes Refl | Yes _ = cong S (renamedCopyCount eqA eqB rename inject wanted rest)
    renamedCopyCount eqA eqB rename inject wanted (wanted :: rest) | Yes Refl | No distinct = void (distinct Refl)
  renamedCopyCount eqA eqB rename inject wanted (head :: rest) | No distinct with (decEq @{classEquality @{eqB}} (rename wanted) (rename head))
    renamedCopyCount eqA eqB rename inject wanted (head :: rest) | No distinct | Yes collapse = void (distinct (inject wanted head collapse))
    renamedCopyCount eqA eqB rename inject wanted (head :: rest) | No distinct | No _ = renamedCopyCount eqA eqB rename inject wanted rest

||| Cassette numbering does not depend on raw owners. Reinterpreting the
||| input classes in an injectively renamed namespace preserves every local
||| copy index, provided the corresponding semantic class prefixes agree.
export
0 stableKeysRespectClassRenaming : {nameA, nameB : Type} -> (eqA : DecEq nameA) -> (eqB : DecEq nameB) ->
  (rename : DecodeClass nameA -> DecodeClass nameB) ->
  ((a, b : DecodeClass nameA) -> rename a = rename b -> a = b) ->
  (prefixL : DecodeClass nameA -> List Nat) -> (prefixR : DecodeClass nameB -> List Nat) ->
  (seen, later : List (DecodeClass nameA)) -> ((group : DecodeClass nameA) -> Elem group later -> prefixL group = prefixR (rename group)) ->
  stableKeysByClass eqA prefixL seen later = stableKeysByClass eqB prefixR (map rename seen) (map rename later)
stableKeysRespectClassRenaming eqA eqB rename inject prefixL prefixR seen [] same = Refl
stableKeysRespectClassRenaming eqA eqB rename inject prefixL prefixR seen (group :: rest) same = cong2 (::)
  (cong2 (++) (same group Here) (cong (\count => [count]) (renamedCopyCount eqA eqB rename inject group seen)))
  (stableKeysRespectClassRenaming eqA eqB rename inject prefixL prefixR (group :: seen) rest (\g, at => same g (There at)))
