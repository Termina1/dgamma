module DGamma.CP5CanonicalLogicalSites

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalInterleavingDecode
import DGamma.CP5CanonicalPhysicalClasses
import DGamma.CP5CanonicalStableSlots
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Membership with a physical index; two identical letters at different
||| sites are deliberately not interchangeable.
public export
data WordSite : {a : Type} -> Nat -> List a -> a -> Type where
  WordSiteHere : {a : Type} -> {letter : a} -> {tail : List a} -> WordSite 0 (letter :: tail) letter
  WordSiteLater : {a : Type} -> {letter, head : a} -> {tail : List a} -> {i : Nat} ->
    WordSite i tail letter -> WordSite (S i) (head :: tail) letter

public export
0 mapWordSite : {a, b : Type} -> (f : a -> b) -> {letters : List a} -> {i : Nat} -> {letter : a} ->
  WordSite i letters letter -> WordSite i (map f letters) (f letter)
mapWordSite f WordSiteHere = WordSiteHere
mapWordSite f (WordSiteLater later) = WordSiteLater (mapWordSite f later)

export
0 unmapWordSite : {a, b : Type} -> (f : a -> b) -> (letters : List a) -> {i : Nat} -> {letter : b} ->
  WordSite i (map f letters) letter -> (original : a ** (WordSite i letters original, f original = letter))
unmapWordSite f (head :: tail) WordSiteHere = (head ** (WordSiteHere, Refl))
unmapWordSite f (head :: tail) (WordSiteLater later) = case unmapWordSite f tail later of
  (original ** (whereAt, exact)) => (original ** (WordSiteLater whereAt, exact))

public export
0 advanceCopy : Bool -> Nat -> Nat
advanceCopy True = S
advanceCopy False = id

||| The logical copy number of this *physical* occurrence, disregarding
||| every preceding occurrence outside its class.
public export
0 wordCopy : {g, a : Type} -> (eq : DecEq g) -> (classify : a -> g) -> (group : g) ->
  {letters : List a} -> {i : Nat} -> {letter : a} -> WordSite i letters letter -> Nat
wordCopy eq classify group WordSiteHere = 0
wordCopy eq classify group (WordSiteLater {head} later) = advanceCopy (classMember eq classify group head) (wordCopy eq classify group later)

private
0 classHits : {g, a : Type} -> (eq : DecEq g) -> (classify : a -> g) -> (letter : a) ->
  classMember eq classify (classify letter) letter = True
classHits eq classify letter with (decEq @{eq} (classify letter) (classify letter))
  classHits eq classify letter | Yes _ = Refl
  classHits eq classify letter | No missing = void (missing Refl)

export
0 wordCopyAtClass : {g, a : Type} -> (eq : DecEq g) -> (classify : a -> g) ->
  {letters : List a} -> {i : Nat} -> {letter : a} -> (site : WordSite i letters letter) ->
  WordSite (wordCopy eq classify (classify letter) site) (classWord eq classify (classify letter) letters) letter
wordCopyAtClass eq classify {letter} (WordSiteHere {tail}) = atHead (classMember eq classify (classify letter) letter) Refl
  where
    0 atHead : (kept : Bool) -> classMember eq classify (classify letter) letter = kept ->
      WordSite 0 (classWord eq classify (classify letter) (letter :: tail)) letter
    atHead True exact = rewrite exact in WordSiteHere
    atHead False exact = void (absurd (trans (sym (classHits eq classify letter)) exact))
wordCopyAtClass eq classify {letter} (WordSiteLater {head} later) with (classMember eq classify (classify letter) head)
  wordCopyAtClass eq classify (WordSiteLater later) | True = WordSiteLater (wordCopyAtClass eq classify later)
  wordCopyAtClass eq classify (WordSiteLater later) | False = wordCopyAtClass eq classify later

export
0 wordCopyFromClass : {g, a : Type} -> (eq : DecEq g) -> (classify : a -> g) -> (letters : List a) ->
  {letter : a} -> {copy : Nat} -> WordSite copy (classWord eq classify (classify letter) letters) letter ->
  (physical : Nat ** (site : WordSite physical letters letter ** wordCopy eq classify (classify letter) site = copy))
wordCopyFromClass eq classify [] none impossible
wordCopyFromClass {g} {a} eq classify (head :: tail) {letter} at with (classMember eq classify (classify letter) head) proof hashed
  wordCopyFromClass eq classify (letter :: tail) WordSiteHere | True = (0 ** WordSiteHere ** Refl)
  wordCopyFromClass eq classify (head :: tail) (WordSiteLater later) | True =
    case wordCopyFromClass eq classify tail later of
      (physical ** site ** exact) => (S physical ** WordSiteLater site **
        trans (cong (\flag => advanceCopy flag (wordCopy eq classify (classify letter) site)) hashed) (cong S exact))
  wordCopyFromClass eq classify (head :: tail) at | False =
    case wordCopyFromClass eq classify tail at of
      (physical ** site ** exact) => (S physical ** WordSiteLater site **
        trans (cong (\flag => advanceCopy flag (wordCopy eq classify (classify letter) site)) hashed) exact)

private
0 copyFromSeen : {name, a : Type} -> (ne : DecEq name) -> (classify : a -> DecodeClass name) ->
  (group : DecodeClass name) -> (head : a) -> (seen : List (DecodeClass name)) ->
  seenClassCopies ne group (classify head :: seen) =
    advanceCopy (classMember (classEquality @{ne}) classify group head) (seenClassCopies ne group seen)
copyFromSeen ne classify group head seen with (decEq @{classEquality @{ne}} group (classify head))
  copyFromSeen ne classify group head seen | Yes exact with (decEq @{classEquality @{ne}} (classify head) group)
    copyFromSeen ne classify group head seen | Yes exact | Yes _ = Refl
    copyFromSeen ne classify group head seen | Yes exact | No reject = void (reject (sym exact))
  copyFromSeen ne classify group head seen | No reject with (decEq @{classEquality @{ne}} (classify head) group)
    copyFromSeen ne classify group head seen | No reject | Yes exact = void (reject (sym exact))
    copyFromSeen ne classify group head seen | No reject | No _ = Refl

private
0 advanceCopyPlus : (flag : Bool) -> (a, b : Nat) -> a + advanceCopy flag b = advanceCopy flag a + b
advanceCopyPlus False a b = Refl
advanceCopyPlus True a b = sym (plusSuccRightSucc a b)

||| Read back the exact semantic rank key at a concrete physical site.
||| Its final coordinate is the position in its own local input word.
export
0 siteStableKey : {name, a : Type} -> (ne : DecEq name) -> (classify : a -> DecodeClass name) ->
  (prefixOf : DecodeClass name -> List Nat) -> (seen : List (DecodeClass name)) ->
  {letters : List a} -> {letter : a} -> {i : Nat} -> (site : WordSite i letters letter) ->
  priorityKeyAt (stableKeysByClass ne prefixOf seen (map classify letters)) i =
    Just (prefixOf (classify letter) ++ [wordCopy (classEquality @{ne}) classify (classify letter) site + seenClassCopies ne (classify letter) seen])
siteStableKey ne classify prefixOf seen WordSiteHere = Refl
siteStableKey ne classify prefixOf seen {letter} (WordSiteLater {head} later) = trans
  (siteStableKey ne classify prefixOf (classify head :: seen) later)
  (cong (\count => Just (prefixOf (classify letter) ++ [count])) (trans
    (cong (wordCopy (classEquality @{ne}) classify (classify letter) later +) (copyFromSeen ne classify (classify letter) head seen))
    (advanceCopyPlus (classMember (classEquality @{ne}) classify (classify letter) head)
      (wordCopy (classEquality @{ne}) classify (classify letter) later) (seenClassCopies ne (classify letter) seen))))

export
0 siteInWord : {a : Type} -> {letters : List a} -> {letter : a} -> {i : Nat} -> WordSite i letters letter -> Elem letter letters
siteInWord WordSiteHere = Here
siteInWord (WordSiteLater later) = There (siteInWord later)

export
0 logicalCopyOrder : {g, a : Type} -> (eq : DecEq g) -> (classify : a -> g) ->
  {letters : List a} -> {x, y : a} -> {i, j : Nat} ->
  (group : g) -> (first : WordSite i letters x) -> (second : WordSite j letters y) ->
  classify x = group -> classify y = group ->
  lt i j = lt (wordCopy eq classify group first) (wordCopy eq classify group second)
logicalCopyOrder eq classify group WordSiteHere WordSiteHere px py = Refl
logicalCopyOrder eq classify {x} group WordSiteHere (WordSiteLater later) px py =
  rewrite trans (cong (\g => classMember eq classify g x) (sym px)) (classHits eq classify x) in Refl
logicalCopyOrder eq classify {y} group (WordSiteLater later) WordSiteHere px py = Refl
logicalCopyOrder eq classify group (WordSiteLater {head} earlier) (WordSiteLater later) px py with (classMember eq classify group head)
  logicalCopyOrder eq classify group (WordSiteLater earlier) (WordSiteLater later) px py | True =
    logicalCopyOrder eq classify group earlier later px py
  logicalCopyOrder eq classify group (WordSiteLater earlier) (WordSiteLater later) px py | False =
    logicalCopyOrder eq classify group earlier later px py

export
0 classDecisionTransport : {g, h, a, b : Type} -> (eqG : DecEq g) -> (eqH : DecEq h) ->
  (classA : a -> g) -> (classB : b -> h) -> (rename : g -> h) ->
  ((x, y : g) -> rename x = rename y -> x = y) -> (move : a -> b) ->
  ((x : a) -> classB (move x) = rename (classA x)) -> (group : g) -> (x : a) ->
  classMember eqG classA group x = classMember eqH classB (rename group) (move x)
classDecisionTransport eqG eqH classA classB rename inject move classes group x with (decEq @{eqG} (classA x) group)
  classDecisionTransport eqG eqH classA classB rename inject move classes group x | Yes found with (decEq @{eqH} (classB (move x)) (rename group))
    classDecisionTransport eqG eqH classA classB rename inject move classes group x | Yes found | Yes _ = Refl
    classDecisionTransport eqG eqH classA classB rename inject move classes group x | Yes found | No reject =
      void (reject (trans (classes x) (cong rename found)))
  classDecisionTransport eqG eqH classA classB rename inject move classes group x | No reject with (decEq @{eqH} (classB (move x)) (rename group))
    classDecisionTransport eqG eqH classA classB rename inject move classes group x | No reject | Yes found =
      void (reject (inject _ _ (trans (sym (classes x)) found)))
    classDecisionTransport eqG eqH classA classB rename inject move classes group x | No reject | No _ = Refl

export
0 logicalCopyTransport : {g, h, a, b : Type} -> (eqG : DecEq g) -> (eqH : DecEq h) ->
  (classA : a -> g) -> (classB : b -> h) -> (rename : g -> h) ->
  ((x, y : g) -> rename x = rename y -> x = y) -> (move : a -> b) ->
  ((x : a) -> classB (move x) = rename (classA x)) -> (group : g) ->
  {letters : List a} -> {letter : a} -> {i : Nat} -> (site : WordSite i letters letter) ->
  wordCopy eqG classA group site = wordCopy eqH classB (rename group) (mapWordSite move site)
logicalCopyTransport eqG eqH classA classB rename inject move classes group WordSiteHere = Refl
logicalCopyTransport eqG eqH classA classB rename inject move classes group (WordSiteLater {head} later) = cong2 advanceCopy
  (classDecisionTransport eqG eqH classA classB rename inject move classes group head)
  (logicalCopyTransport eqG eqH classA classB rename inject move classes group later)

export
0 classWordTransport : {g, h, a, b : Type} -> (eqG : DecEq g) -> (eqH : DecEq h) ->
  (classA : a -> g) -> (classB : b -> h) -> (rename : g -> h) ->
  ((x, y : g) -> rename x = rename y -> x = y) -> (move : a -> b) ->
  ((x : a) -> classB (move x) = rename (classA x)) -> (group : g) -> (letters : List a) ->
  map move (classWord eqG classA group letters) = classWord eqH classB (rename group) (map move letters)
classWordTransport eqG eqH classA classB rename inject move classes group [] = Refl
classWordTransport eqG eqH classA classB rename inject move classes group (head :: rest) with (classMember eqG classA group head) proof selected
  classWordTransport eqG eqH classA classB rename inject move classes group (head :: rest) | True =
    rewrite sym (trans (sym selected) (classDecisionTransport eqG eqH classA classB rename inject move classes group head)) in
      cong (move head ::) (classWordTransport eqG eqH classA classB rename inject move classes group rest)
  classWordTransport eqG eqH classA classB rename inject move classes group (head :: rest) | False =
    rewrite sym (trans (sym selected) (classDecisionTransport eqG eqH classA classB rename inject move classes group head)) in
      classWordTransport eqG eqH classA classB rename inject move classes group rest

export
0 wordSiteUnique : {a : Type} -> {xs : List a} -> {x : a} -> {i : Nat} ->
  (first, second : WordSite i xs x) -> first = second
wordSiteUnique WordSiteHere WordSiteHere = Refl
wordSiteUnique (WordSiteLater first) (WordSiteLater second) = cong WordSiteLater (wordSiteUnique first second)

export
0 wordSiteItemUnique : {a : Type} -> {xs : List a} -> {x, y : a} -> {i : Nat} ->
  WordSite i xs x -> WordSite i xs y -> x = y
wordSiteItemUnique WordSiteHere WordSiteHere = Refl
wordSiteItemUnique (WordSiteLater first) (WordSiteLater second) = wordSiteItemUnique first second

export
0 siteSlotLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  {slots : List (GuardSlot name key world error value)} -> {x : GuardSlot name key world error value} -> {i : Nat} ->
  WordSite i slots x -> slotAt slots i = Just x
siteSlotLookup WordSiteHere = Refl
siteSlotLookup (WordSiteLater later) = siteSlotLookup later

private
0 readCatalogueAtSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {slots : List (GuardSlot name key world error value)} ->
  (catalogue : WordCatalogEntries protocol (map slotAction slots)) -> {i : Nat} -> {row : GuardSlot name key world error value} ->
  (site : WordSite i slots row) ->
  readSlotCatalog {protocol} slots catalogue i (siteSlotLookup site) = catalogueAtMember {protocol} slots catalogue (siteInWord site)
readCatalogueAtSite (current, _) WordSiteHere = Refl
readCatalogueAtSite (_, tail) (WordSiteLater later) = readCatalogueAtSite tail later

export
0 indexedCatalogueAtSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (first : GuardSlot name key world error value) ->
  (rest : List (GuardSlot name key world error value)) -> (catalogue : WordCatalogEntries protocol (map slotAction (first :: rest))) ->
  {i : Nat} -> {row : GuardSlot name key world error value} -> (site : WordSite i (first :: rest) row) ->
  replace {p = ActionCatalogEntries protocol} (slotLabelPresent first rest i row (siteSlotLookup site))
    (catalogueAtID protocol first rest catalogue i) = catalogueAtMember {protocol} (first :: rest) catalogue (siteInWord site)
indexedCatalogueAtSite {name} {key} {world} {error} {value} protocol first rest catalogue {i} {row} site =
  trans (cong (\entry => replace {p = ActionCatalogEntries protocol} (slotLabelPresent first rest i row (siteSlotLookup site)) entry)
    (cutWrite (Just row) (siteSlotLookup site))) (trans
      (cancelCast (slotLabelPresent first rest i row (siteSlotLookup site)) (readSlotCatalog {protocol} (first :: rest) catalogue i (siteSlotLookup site)))
      (readCatalogueAtSite {protocol} catalogue site))
  where
    0 cutWrite : (seen : Maybe (GuardSlot name key world error value)) -> (witness : slotAt (first :: rest) i = seen) ->
      catalogueAtID protocol first rest catalogue i = catalogueAtCut protocol first rest catalogue i seen witness
    cutWrite _ Refl = Refl

    0 cancelCast : {a, b : Action name key value world error} -> (same : a = b) -> (entries : ActionCatalogEntries protocol b) ->
      replace {p = ActionCatalogEntries protocol} same (replace {p = ActionCatalogEntries protocol} (sym same) entries) = entries
    cancelCast Refl entries = Refl

export
0 slotLookupSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  (slots : List (GuardSlot name key world error value)) -> (i : Nat) -> {x : GuardSlot name key world error value} ->
  slotAt slots i = Just x -> WordSite i slots x
slotLookupSite [] _ exact = void (nothingIsNotJust exact)
slotLookupSite (first :: rest) 0 exact = replace {p = WordSite 0 (first :: rest)} (justInjective exact) WordSiteHere
slotLookupSite (first :: rest) (S i) exact = WordSiteLater (slotLookupSite rest i exact)

private
0 nextNumberedMember : (start, count : Nat) -> {i : Nat} -> Elem i (numberSlots start count) -> Elem (S i) (numberSlots (S start) count)
nextNumberedMember start (S n) Here = Here
nextNumberedMember start (S n) (There later) = There (nextNumberedMember (S start) n later)

export
0 siteInNumberedSlots : {a : Type} -> {slots : List a} -> {row : a} -> {i : Nat} -> WordSite i slots row ->
  Elem i (numberSlots 0 (length slots))
siteInNumberedSlots WordSiteHere = Here
siteInNumberedSlots (WordSiteLater {tail} later) = There (nextNumberedMember 0 (length tail) (siteInNumberedSlots later))
