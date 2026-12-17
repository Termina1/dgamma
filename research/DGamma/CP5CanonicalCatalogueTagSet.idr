module DGamma.CP5CanonicalCatalogueTagSet

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5CanonicalCursor
import Data.List
import Data.List.Elem
import Data.Nat
import Data.Nat.Order.Properties
import Decidable.Equality

%default total
%unbound_implicits off

private
0 sameProof : {a : Type} -> {x, y : a} -> (0 p, q : x = y) -> p = q
sameProof Refl Refl = Refl

||| Native catalogue entries carry no semantic choice beyond the tag. The
||| attached exact component equation is proof-irrelevant.
export
0 catalogEntryByTag : {key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {component : Component key value world error} ->
  (x, y : CatalogEntry protocol component) -> catalogTag x = catalogTag y -> x = y
catalogEntryByTag {protocol} {component} (MkCatalogEntry x px) (MkCatalogEntry y py) same = token x y same px py
  where
    0 token : (a, b : Nat) -> a = b -> (0 pa : registrationCatalog protocol a = Just component) ->
      (0 pb : registrationCatalog protocol b = Just component) ->
      MkCatalogEntry {protocol} {component} a pa = MkCatalogEntry {protocol} {component} b pb
    token a a Refl pa pb = cong (\pf => MkCatalogEntry {protocol} {component} a pf) (sameProof pa pb)

public export
0 HasCatalogueTag : {key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {component : Component key value world error} ->
  Nat -> List (CatalogEntry protocol component) -> Type
HasCatalogueTag tag entries = Elem tag (map catalogTag entries)

public export
data AscendingCatalogue : {key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {component : Component key value world error} ->
  List (CatalogEntry protocol component) -> Type where
  EndCatalog : {key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {component : Component key value world error} -> AscendingCatalogue {protocol} {component} []
  NextCatalog : {key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {component : Component key value world error} ->
    {entry : CatalogEntry protocol component} -> {remaining : List (CatalogEntry protocol component)} ->
    (0 above : (tag : Nat) -> HasCatalogueTag tag remaining -> LT (catalogTag entry) tag) ->
    AscendingCatalogue remaining -> AscendingCatalogue (entry :: remaining)

public export
record CanonicalCatalogue {key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {component : Component key value world error}
  (raw : List (CatalogEntry protocol component)) where
  constructor MkCanonicalCatalogue
  canonicalEntries : List (CatalogEntry protocol component)
  0 ascendingEntries : AscendingCatalogue canonicalEntries
  0 sameTags : (tag : Nat) -> (HasCatalogueTag tag raw -> HasCatalogueTag tag canonicalEntries,
    HasCatalogueTag tag canonicalEntries -> HasCatalogueTag tag raw)

private
0 insertCanonicalTag : {key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {component : Component key value world error} ->
  (entry : CatalogEntry protocol component) -> (entries : List (CatalogEntry protocol component)) ->
  AscendingCatalogue entries -> CanonicalCatalogue (entry :: entries)
insertCanonicalTag entry [] EndCatalog = MkCanonicalCatalogue [entry] (NextCatalog (\_, none => void (uninhabited none)) EndCatalog) (\_ => (id, id))
insertCanonicalTag {key} {world} {error} {value} {protocol} {component} entry (head :: entries) (NextCatalog above ordered) =
  decide (isLT (catalogTag entry) (catalogTag head)) (decEq (catalogTag entry) (catalogTag head))
  where
    0 before : LT (catalogTag entry) (catalogTag head) -> (tag : Nat) -> HasCatalogueTag tag (head :: entries) -> LT (catalogTag entry) tag
    before prior _ Here = prior
    before prior tag (There later) = transitive prior (lteSuccLeft (above tag later))

    0 skipDuplicate : catalogTag entry = catalogTag head -> (tag : Nat) -> HasCatalogueTag tag (entry :: head :: entries) -> HasCatalogueTag tag (head :: entries)
    skipDuplicate same _ Here = replace {p = \key => HasCatalogueTag key (head :: entries)} (sym same) Here
    skipDuplicate same tag (There later) = later

    0 tailMerged : LT (catalogTag head) (catalogTag entry) -> CanonicalCatalogue (entry :: entries) -> CanonicalCatalogue (entry :: head :: entries)
    tailMerged prior merged = MkCanonicalCatalogue (head :: canonicalEntries merged)
      (NextCatalog (\tag, from => beforeMerged tag (snd (sameTags merged tag) from)) (ascendingEntries merged)) (\tag => (forth tag, back tag))
      where
        0 beforeMerged : (tag : Nat) -> HasCatalogueTag tag (entry :: entries) -> LT (catalogTag head) tag
        beforeMerged _ Here = prior
        beforeMerged tag (There later) = above tag later

        0 forth : (tag : Nat) -> HasCatalogueTag tag (entry :: head :: entries) -> HasCatalogueTag tag (head :: canonicalEntries merged)
        forth _ Here = There (fst (sameTags merged (catalogTag entry)) Here)
        forth _ (There Here) = Here
        forth tag (There (There later)) = There (fst (sameTags merged tag) (There later))

        0 shift : (tag : Nat) -> HasCatalogueTag tag (entry :: entries) -> HasCatalogueTag tag (entry :: head :: entries)
        shift _ Here = Here
        shift tag (There later) = There (There later)

        0 back : (tag : Nat) -> HasCatalogueTag tag (head :: canonicalEntries merged) -> HasCatalogueTag tag (entry :: head :: entries)
        back _ Here = There Here
        back tag (There later) = shift tag (snd (sameTags merged tag) later)

    0 decide : Dec (LT (catalogTag entry) (catalogTag head)) -> Dec (catalogTag entry = catalogTag head) -> CanonicalCatalogue (entry :: head :: entries)
    decide (Yes smaller) _ = MkCanonicalCatalogue (entry :: head :: entries)
      (NextCatalog (before smaller) (NextCatalog above ordered)) (\_ => (id, id))
    decide (No _) (Yes same) = MkCanonicalCatalogue (head :: entries) (NextCatalog above ordered) (\tag => (skipDuplicate same tag, There))
    decide (No notEarlier) (No distinct) = case isLT (catalogTag head) (catalogTag entry) of
      Yes earlier => tailMerged earlier (insertCanonicalTag entry entries ordered)
      No notLater => void (distinct (antisymmetric (notLTImpliesGTE notLater) (notLTImpliesGTE notEarlier)))

||| Normalize a finite authenticated tag set. Order and duplicate proof
||| tokens cannot make a presentation-dependent verifier input.
export
0 canonicalCatalogue : {key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {component : Component key value world error} ->
  (raw : List (CatalogEntry protocol component)) -> CanonicalCatalogue raw
canonicalCatalogue [] = MkCanonicalCatalogue [] EndCatalog (\_ => (id, id))
canonicalCatalogue (head :: rest) = case canonicalCatalogue rest of
  MkCanonicalCatalogue normalized ordered corresponds => case insertCanonicalTag head normalized ordered of
    MkCanonicalCatalogue inserted ascending same => MkCanonicalCatalogue inserted ascending
      (\tag => (\at => fst (same tag) (keep (fst (corresponds tag)) at),
                \at => keep (snd (corresponds tag)) (snd (same tag) at)))
  where
    0 keep : {xs, ys : List (CatalogEntry protocol component)} -> {tag : Nat} ->
      (HasCatalogueTag tag xs -> HasCatalogueTag tag ys) -> HasCatalogueTag tag (head :: xs) -> HasCatalogueTag tag (head :: ys)
    keep go Here = Here
    keep go (There later) = There (go later)

private
0 commonSortedTags : {key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {component : Component key value world error} ->
  (left, right : List (CatalogEntry protocol component)) -> AscendingCatalogue left -> AscendingCatalogue right ->
  ((tag : Nat) -> (HasCatalogueTag tag left -> HasCatalogueTag tag right, HasCatalogueTag tag right -> HasCatalogueTag tag left)) -> left = right
commonSortedTags [] [] EndCatalog EndCatalog same = Refl
commonSortedTags [] (head :: rest) EndCatalog (NextCatalog _ _) same = void (uninhabited (snd (same (catalogTag head)) Here))
commonSortedTags (head :: rest) [] (NextCatalog _ _) EndCatalog same = void (uninhabited (fst (same (catalogTag head)) Here))
commonSortedTags {key} {world} {error} {value} {protocol} {component} (x :: xs) (y :: ys) (NextCatalog aboveL orderedL) (NextCatalog aboveR orderedR) same =
  align y (catalogEntryByTag x y (antisymmetric
    (lowerBound x (catalogTag y) xs aboveL (snd (same (catalogTag y)) Here))
    (lowerBound y (catalogTag x) ys aboveR (fst (same (catalogTag x)) Here)))) aboveR same
  where
    0 lowerBound : (first : CatalogEntry protocol component) -> (tag : Nat) -> (rest : List (CatalogEntry protocol component)) ->
      ((tag : Nat) -> HasCatalogueTag tag rest -> LT (catalogTag first) tag) ->
      HasCatalogueTag tag (first :: rest) -> LTE (catalogTag first) tag
    lowerBound first _ rest above Here = reflexive
    lowerBound first tag rest above (There next) = lteSuccLeft (above tag next)

    0 peel : (here : CatalogEntry protocol component) -> (rest : List (CatalogEntry protocol component)) ->
      (tag : Nat) -> Not (tag = catalogTag here) -> HasCatalogueTag tag (here :: rest) -> HasCatalogueTag tag rest
    peel here rest _ absent Here = void (absent Refl)
    peel here rest tag absent (There later) = later

    0 align : (head : CatalogEntry protocol component) -> x = head ->
      ((tag : Nat) -> HasCatalogueTag tag ys -> LT (catalogTag head) tag) ->
      ((tag : Nat) -> (HasCatalogueTag tag (x :: xs) -> HasCatalogueTag tag (head :: ys),
        HasCatalogueTag tag (head :: ys) -> HasCatalogueTag tag (x :: xs))) -> x :: xs = head :: ys
    align _ Refl aboveR same = cong (x ::) (commonSortedTags xs ys orderedL orderedR
      (\tag => (\at => peel x ys tag (\same => succNotLTEpred (replace {p = LTE (S (catalogTag x))} same (aboveL tag at)))
                    (fst (same tag) (There at)),
                \at => peel x xs tag (\same => succNotLTEpred (replace {p = LTE (S (catalogTag x))} same (aboveR tag at)))
                    (snd (same tag) (There at)))))

||| Equality of the *catalogue projection* is set equality of admitted tags,
||| not source-proof equality or the order in which the source supplied it.
export
0 canonicalCatalogueIgnoresPresentation : {key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {component : Component key value world error} ->
  (left, right : List (CatalogEntry protocol component)) ->
  ((tag : Nat) -> (HasCatalogueTag tag left -> HasCatalogueTag tag right, HasCatalogueTag tag right -> HasCatalogueTag tag left)) ->
  canonicalEntries (canonicalCatalogue left) = canonicalEntries (canonicalCatalogue right)
canonicalCatalogueIgnoresPresentation left right same = commonSortedTags
  (canonicalEntries (canonicalCatalogue left)) (canonicalEntries (canonicalCatalogue right))
  (ascendingEntries (canonicalCatalogue left)) (ascendingEntries (canonicalCatalogue right))
  (\tag => (fst (sameTags (canonicalCatalogue right) tag) . fst (same tag) . snd (sameTags (canonicalCatalogue left) tag),
            fst (sameTags (canonicalCatalogue left) tag) . snd (same tag) . snd (sameTags (canonicalCatalogue right) tag)))

||| Sorted authenticated permit tables are literally equal once their tag
||| sets agree. Equality of the certificate proofs is not a new premise.
export
0 ascendingCatalogueSameTags : {key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {component : Component key value world error} ->
  (left, right : List (CatalogEntry protocol component)) -> AscendingCatalogue left -> AscendingCatalogue right ->
  ((tag : Nat) -> (HasCatalogueTag tag left -> HasCatalogueTag tag right, HasCatalogueTag tag right -> HasCatalogueTag tag left)) -> left = right
ascendingCatalogueSameTags = commonSortedTags

public export
0 ActionTagsSubset : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (action : Action name key value world error) ->
  ActionCatalogEntries protocol action -> ActionCatalogEntries protocol action -> Type
ActionTagsSubset protocol (OInsert _ (ChildOf _) _) xs ys = (tag : Nat) -> HasCatalogueTag tag xs -> HasCatalogueTag tag ys
ActionTagsSubset protocol _ _ _ = Unit

public export
0 WordTagsSubset : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (actions : List (Action name key value world error)) ->
  WordCatalogEntries protocol actions -> WordCatalogEntries protocol actions -> Type
WordTagsSubset protocol [] _ _ = Unit
WordTagsSubset protocol (x :: xs) (a, as) (b, bs) = (ActionTagsSubset protocol x a b, WordTagsSubset protocol xs as bs)

public export
0 ActionCatalogueSorted : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (action : Action name key value world error) ->
  ActionCatalogEntries protocol action -> Type
ActionCatalogueSorted protocol (OInsert _ (ChildOf _) _) es = AscendingCatalogue es
ActionCatalogueSorted protocol _ _ = Unit

public export
0 WordCatalogueSorted : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (actions : List (Action name key value world error)) ->
  WordCatalogEntries protocol actions -> Type
WordCatalogueSorted protocol [] _ = Unit
WordCatalogueSorted protocol (x :: xs) (e, es) = (ActionCatalogueSorted protocol x e, WordCatalogueSorted protocol xs es)
