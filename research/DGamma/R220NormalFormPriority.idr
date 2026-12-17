module DGamma.R220NormalFormPriority

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardSearch
import DGamma.Metatheory
import DGamma.R174O17ProvisionProtocol
import DGamma.R220OrderFreeInputs
import DGamma.Section3Example
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 priorityDecision : (rank : Nat -> Nat) -> (x, y : Nat) -> Dec (Prefer rank x y)
priorityDecision rank x y = case isLT (rank x) (rank y) of
  Yes below => Yes (LowerRank below)
  No notBelow => case decEq (rank x) (rank y) of
    No different => No (reject notBelow different)
    Yes ties => case isLTE x y of
      Yes first => Yes (EarlierID ties first)
      No notFirst => No (rejectID notBelow notFirst)
  where
    0 reject : Not (LT (rank x) (rank y)) -> Not (rank x = rank y) -> Not (Prefer rank x y)
    reject below different (LowerRank earlier) = below earlier
    reject below different (EarlierID tied _) = different tied

    0 rejectID : Not (LT (rank x) (rank y)) -> Not (LTE x y) -> Not (Prefer rank x y)
    rejectID below earlier (LowerRank smaller) = below smaller
    rejectID below earlier (EarlierID _ order) = earlier order

public export
0 isPreferred : (Nat -> Nat) -> Nat -> Nat -> Bool
isPreferred rank x y = case priorityDecision rank x y of
  Yes _ => True
  No _ => False

private
0 certainlyPreferred : (rank : Nat -> Nat) -> (x, y : Nat) -> isPreferred rank x y = True -> Prefer rank x y
certainlyPreferred rank x y good with (priorityDecision rank x y)
  certainlyPreferred rank x y good | Yes actual = actual
  certainlyPreferred rank x y Refl | No _ impossible

public export
0 prefixEnabled : PairAction -> PairState -> Bool
prefixEnabled (OInsert _ (ChildOf p) _) cut = case lookupFiber @{pairNames} p (registry cut) of
  Nothing => False
  Just fiber => case fiberLifecycle fiber of
    Reloading (_ :: _) _ _ => True
    _ => False
prefixEnabled (ORetire n) cut = isJust (lookupFiber @{pairNames} n (registry cut))
prefixEnabled (ORemove n) cut = isJust (lookupFiber @{pairNames} n (registry cut))
prefixEnabled _ _ = True

private
0 realYieldCursor : (child, p : Nat) -> (component : Component ToyKey ToyValue ToyRuntime String) ->
  (cut : PairState) -> ParentRegistrationYield r174ProvisionProtocol pairNames p component cut ->
  prefixEnabled (OInsert child (ChildOf p) component) cut = True
realYieldCursor child p component cut yield = rewrite parentFoundAtYield yield in rewrite parentAtYield yield in Refl

private
0 licensedAndChecked : (action : PairAction) -> (cut : PairState) -> {0 next, end : PairState} ->
  (tag : RuleTag) -> checkedApplyAction @{pairNames} @{pairKeys} action cut = Just (tag, next) ->
  (0 rest : Transitions next end) -> RegistrationStepDiscipline r174ProvisionProtocol pairNames action cut rest ->
  prefixEnabled action cut = True
licensedAndChecked (OInsert n (ChildOf p) c) cut _ _ rest (yield, _) = realYieldCursor n p c cut yield
licensedAndChecked (OInsert n Root c) _ _ _ _ _ = Refl
licensedAndChecked (ORetire n) cut tag fires rest _ = seen (lookupFiber @{pairNames} n (registry cut)) Refl
  where
    0 seen : (found : Maybe (Fiber Nat ToyKey ToyValue ToyRuntime String)) -> lookupFiber @{pairNames} n (registry cut) = found ->
      prefixEnabled (ORetire n) cut = True
    seen Nothing absent = void (nothingIsNotJust (trans (sym (rewrite absent in Refl)) fires))
    seen (Just _) present = rewrite present in Refl
licensedAndChecked (ORemove n) cut tag fires rest _ = seen (lookupFiber @{pairNames} n (registry cut)) Refl
  where
    0 seen : (found : Maybe (Fiber Nat ToyKey ToyValue ToyRuntime String)) -> lookupFiber @{pairNames} n (registry cut) = found ->
      prefixEnabled (ORemove n) cut = True
    seen Nothing absent = void (nothingIsNotJust (trans (sym (rewrite absent in Refl)) fires))
    seen (Just _) present = rewrite present in Refl
licensedAndChecked (LBegin n) _ _ _ _ _ = Refl
licensedAndChecked (LAdvance n) _ _ _ _ _ = Refl
licensedAndChecked (LLeave n) _ _ _ _ _ = Refl
licensedAndChecked (LDivert n) _ _ _ _ _ = Refl
licensedAndChecked (LUnload n) _ _ _ _ _ = Refl

public export
0 boundOne : (Nat -> Nat) -> (Nat -> PairAction) -> PairState -> Nat -> Nat -> Bool
boundOne rank label cut chosen contender = isPreferred rank chosen contender || not (prefixEnabled (label contender) cut)

public export
0 boundAt : (Nat -> Nat) -> (Nat -> PairAction) -> PairState -> List Nat -> Nat -> Bool
boundAt rank label cut pool chosen = allList (boundOne rank label cut chosen) pool

private
0 allAt : (test : Nat -> Bool) -> (pool : List Nat) -> (n : Nat) -> Elem n pool -> allList test pool = True -> test n = True
allAt test (n :: tail) n Here allGood = boolAndLeft _ _ allGood
allAt test (m :: tail) n (There member) allGood = allAt test tail n member (boolAndRight _ _ allGood)

private
0 compareAt : (rank : Nat -> Nat) -> (label : Nat -> PairAction) -> (cut : PairState) ->
  (pool : List Nat) -> (chosen, contender : Nat) -> boundAt rank label cut pool chosen = True ->
  Elem contender pool -> prefixEnabled (label contender) cut = True -> Prefer rank chosen contender
compareAt rank label cut pool chosen contender allGood member enabled =
  certainlyPreferred rank chosen contender (derive (isPreferred rank chosen contender) Refl)
  where
    0 success : boundOne rank label cut chosen contender = True
    success = allAt (boundOne rank label cut chosen) pool contender member allGood

    0 derive : (pref : Bool) -> isPreferred rank chosen contender = pref -> isPreferred rank chosen contender = True
    derive True exact = exact
    derive False exact = void (absurd (trans (sym observed) success))
      where
        0 observed : boundOne rank label cut chosen contender = False
        observed = rewrite exact in rewrite enabled in Refl

public export
0 inPool : Nat -> List Nat -> Bool
inPool node pool = case isElem node pool of
  Yes _ => True
  No _ => False

private
0 readPool : (node : Nat) -> (pool : List Nat) -> inPool node pool = True -> Elem node pool
readPool node pool present with (isElem node pool)
  readPool node pool _ | Yes actual = actual
  readPool node pool Refl | No _ impossible

||| Only use the known tape's actual reached cuts. The audit at a prefix
||| scans the remaining IDs once (plus their incoming edges), not all tails.
public export
0 prefixAudit : (Nat -> Nat) -> (label : Nat -> PairAction) -> (pool, wish : List Nat) ->
  {0 start, end : PairState} -> {0 trace : Transitions start end} -> CanonicalWord pairNames pairKeys (map label wish) trace -> Bool
prefixAudit rank label pool [] WordEnd = True
prefixAudit rank label pool (x :: xs) (WordStep {first} _ _ _ _ rest) =
  inPool x pool && (boundAt rank label first pool x && prefixAudit rank label (stripVertex x pool) xs rest)

private
0 stripKeepsFresh : (x : Nat) -> (xs : List Nat) -> Not (Elem x xs) -> stripVertex x xs = xs
stripKeepsFresh x [] fresh = Refl
stripKeepsFresh x (y :: ys) fresh with (decEq x y)
  stripKeepsFresh y (y :: ys) fresh | Yes Refl = void (fresh Here)
  stripKeepsFresh x (y :: ys) fresh | No _ = cong (y ::) (stripKeepsFresh x ys (\member => fresh (There member)))

private
0 stripKnownHead : (x : Nat) -> (xs : List Nat) -> Not (Elem x xs) -> stripVertex x (x :: xs) = xs
stripKnownHead x xs fresh with (decEq x x)
  stripKnownHead x xs fresh | Yes _ = stripKeepsFresh x xs fresh
  stripKnownHead x xs fresh | No false = void (false Refl)

||| A complete admitted contender either makes the same next choice, hence
||| has the same next native cut, or loses at its first differing ID. A
||| smaller child birth may have a native O-Insert guard yet still be
||| rejected because its actual parent is not Reloading at that cut.
export
0 preferAuditedWord : (rank : Nat -> Nat) -> (label : Nat -> PairAction) ->
  (pool, wish, seen : List Nat) -> {0 start, end, otherEnd : PairState} ->
  {0 known : Transitions start end} -> {0 actual : Transitions start otherEnd} ->
  (word : CanonicalWord pairNames pairKeys (map label wish) known) -> prefixAudit rank label pool wish word = True ->
  CanonicalWord pairNames pairKeys (map label seen) actual -> RegistrationDiscipline r174ProvisionProtocol pairNames actual ->
  SameVertices pool seen -> UniqueKeys seen -> LexPriority rank wish seen
preferAuditedWord rank label pool [] seen WordEnd _ _ _ _ _ = EndPriority
preferAuditedWord rank label pool (x :: xs) [] (WordStep {first} _ _ _ _ _) ok WordEnd _ same _ =
  void (uninhabited (fst (same x) (readPool x pool (boolAndLeft _ _ ok))))
preferAuditedWord rank label pool (x :: xs) (y :: ys)
  (WordStep {first} {middle} _ _ fires _ wanted) ok (WordStep {middle = target} _ otherTag ran rest contender)
  (RegistrationDisciplineStep _ _ permit later) same (UniqueCons fresh unique) =
  decide (decEq x y)
  where
    0 atCut : boundAt rank label first pool x = True
    atCut = boolAndLeft _ _ (boolAndRight _ _ ok)

    0 tailOK : prefixAudit rank label (stripVertex x pool) xs wanted = True
    tailOK = boolAndRight _ _ (boolAndRight _ _ ok)

    0 decide : Dec (x = y) -> LexPriority rank (x :: xs) (y :: ys)
    decide (No differs) = BetterPriorityHead differs
      (compareAt rank label first pool x y atCut (snd (same y) Here)
        (licensedAndChecked (label y) first otherTag ran rest permit))
    decide (Yes exact) = replace {p = \head => LexPriority rank (x :: xs) (head :: ys)} exact
      (SamePriorityHead (compareTail target rest contender later (cong snd (justInjective (trans (sym localRan) fires)))))
      where
        0 localRan : checkedApplyAction @{pairNames} @{pairKeys} (label x) first = Just (otherTag, target)
        localRan = replace {p = \idx => checkedApplyAction @{pairNames} @{pairKeys} (label idx) first = Just (otherTag, target)} (sym exact) ran

        0 freshX : Not (Elem x ys)
        freshX member = fresh (replace {p = \idx => Elem idx ys} exact member)

        0 sameX : SameVertices pool (x :: ys)
        sameX = replace {p = \idx => SameVertices pool (idx :: ys)} (sym exact) same

        0 compareTail : (cut : PairState) -> (0 tape : Transitions cut otherEnd) ->
          CanonicalWord pairNames pairKeys (map label ys) tape -> RegistrationDiscipline r174ProvisionProtocol pairNames tape ->
          cut = middle -> LexPriority rank xs ys
        compareTail _ tape word licenses Refl = preferAuditedWord rank label (stripVertex x pool) xs ys wanted tailOK word licenses
          (replace {p = SameVertices (stripVertex x pool)} (stripKnownHead x ys freshX)
            (stripSameVertices x pool (x :: ys) sameX)) unique

private
0 unpackChecked : {0 a : Type} -> (test : Maybe a) -> isJust test = True -> a
unpackChecked Nothing Refl impossible
unpackChecked (Just found) _ = found

||| Build the least-word certificate directly from one accepted word and
||| its audit. The permutation space is referenced only in erased evidence.
export
0 leastFromAuditedWord : (edge : Nat -> Nat -> Bool) -> (rank : Nat -> Nat) -> (label : Nat -> PairAction) ->
  (start : PairState) -> (0 empty : bindings (registry start) = []) ->
  (permits : (id : Nat) -> ActionCatalogEntries r174ProvisionProtocol (label id)) ->
  (pool, wish : List Nat) -> {0 end : PairState} -> {0 tape : Transitions start end} ->
  (word : CanonicalWord pairNames pairKeys (map label wish) tape) ->
  UniqueKeys pool -> Reorders pool wish -> prefixAudit rank label pool wish word = True ->
  isJust (checkLicensedGuardCandidate pairNames pairKeys r174ProvisionProtocol start empty edge label permits wish) = True ->
  (best : LeastCheckedWord rank
    (LicensedGuardWord Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol pairNames pairKeys start edge label)
    (checkLicensedGuardCandidate pairNames pairKeys r174ProvisionProtocol start empty edge label permits) (allOccurrenceOrders pool) **
    selectedWord best = wish)
leastFromAuditedWord edge rank label start empty permits pool wish word domainUnique permutation audit accepted =
  (MkLeastCheckedWord wish (unpackChecked (checkLicensedGuardCandidate pairNames pairKeys r174ProvisionProtocol
    start empty edge label permits wish) accepted) (occurrenceEnumerationCovers permutation) accepted minimal ** Refl)
  where
    0 minimal : (candidate : List Nat) -> Elem candidate (allOccurrenceOrders pool) ->
      isJust (checkLicensedGuardCandidate pairNames pairKeys r174ProvisionProtocol start empty edge label permits candidate) = True ->
      LexPriority rank wish candidate
    minimal candidate enumerates valid = compare (unpackChecked (checkLicensedGuardCandidate pairNames pairKeys r174ProvisionProtocol
      start empty edge label permits candidate) valid) (occurrenceEnumerationSound pool enumerates)
      where
        0 compare : LicensedGuardWord Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol pairNames pairKeys start edge label candidate ->
          Reorders pool candidate -> LexPriority rank wish candidate
        compare (MkLicensedGuardWord native _ disciplined) reordered =
          preferAuditedWord rank label pool wish candidate word audit (wordEvidence (checkedWordRun native)) disciplined
            (reordersSameVertices reordered) (reordersUnique reordered domainUnique)

||| Keep a supplied native witness at the proved winning word. This avoids
||| unfolding the verifier to read the witness's concrete endpoint.
export
0 keepAuditedWitness : {rank : Nat -> Nat} -> {valid : List Nat -> Type} ->
  {check : (ids : List Nat) -> Maybe (valid ids)} -> {attempts : List (List Nat)} ->
  (word : List Nat) -> (witness : valid word) ->
  (best : LeastCheckedWord rank valid check attempts ** selectedWord best = word) ->
  (best : LeastCheckedWord rank valid check attempts ** exact : selectedWord best = word **
    replace {p = valid} exact (selectedWitness best) = witness)
keepAuditedWitness _ witness (MkLeastCheckedWord word _ occurs accepted least ** Refl) =
  (MkLeastCheckedWord word witness occurs accepted least ** Refl ** Refl)

||| Eliminate the dependent certificate while the search domain is abstract;
||| a closed case expression may elaborate the full permutation list.
export
0 withAuditedChoice : {rank : Nat -> Nat} -> {valid : List Nat -> Type} ->
  {check : (ids : List Nat) -> Maybe (valid ids)} -> {attempts : List (List Nat)} -> {word : List Nat} ->
  {witness : valid word} -> {result : Type} ->
  (best : LeastCheckedWord rank valid check attempts ** exact : selectedWord best = word **
    replace {p = valid} exact (selectedWitness best) = witness) ->
  ((best : LeastCheckedWord rank valid check attempts) -> (exact : selectedWord best = word) ->
    replace {p = valid} exact (selectedWitness best) = witness -> result) -> result
withAuditedChoice (best ** exact ** same) use = use best exact same
