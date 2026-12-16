module DGamma.CP5CanonicalStableChoice

import DGamma.Coeffects
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardSearch
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Data.Nat.Order.Properties

%default total
%unbound_implicits off

private
0 antisymmetricWord : {rank : Nat -> Nat} -> {xs, ys : List Nat} ->
  LexPriority rank xs ys -> LexPriority rank ys xs -> xs = ys
antisymmetricWord EndPriority EndPriority = Refl
antisymmetricWord (SamePriorityHead {head} a) (SamePriorityHead b) = cong (head ::) (antisymmetricWord a b)
antisymmetricWord (SamePriorityHead _) (BetterPriorityHead distinct _) = void (distinct Refl)
antisymmetricWord (BetterPriorityHead distinct _) (SamePriorityHead _) = void (distinct Refl)
antisymmetricWord (BetterPriorityHead distinct a) (BetterPriorityHead _ b) = void (distinct (preferUnique a b))

||| Stable addresses are the actual vertices. Native proof types and
||| catalog tables need not be definitionally equal across presentations:
||| minimization only observes whether rechecking a complete word succeeds.
export
0 checkedChoiceFromSameStableInputs : {rank : Nat -> Nat} -> {validL, validR : List Nat -> Type} ->
  {checkL : (ids : List Nat) -> Maybe (validL ids)} -> {checkR : (ids : List Nat) -> Maybe (validR ids)} ->
  (rosterL, rosterR : List Nat) -> UniqueKeys rosterL -> UniqueKeys rosterR -> SameVertices rosterL rosterR ->
  ((ids : List Nat) -> Reorders rosterL ids -> Reorders rosterR ids -> isJust (checkL ids) = isJust (checkR ids)) ->
  (left : LeastCheckedWord rank validL checkL (allOccurrenceOrders rosterL)) ->
  (right : LeastCheckedWord rank validR checkR (allOccurrenceOrders rosterR)) -> selectedWord left = selectedWord right
checkedChoiceFromSameStableInputs rosterL rosterR uniqueL uniqueR same agree left right =
  compare (occurrenceEnumerationSound rosterL (enumerated left)) (occurrenceEnumerationSound rosterR (enumerated right))
  where
    0 compare : Reorders rosterL (selectedWord left) -> Reorders rosterR (selectedWord right) -> selectedWord left = selectedWord right
    compare leftIn rightIn = finish
      (reorderFromDistinctVertices rosterR (selectedWord left) uniqueR (reordersUnique leftIn uniqueL)
        (\node => (\member => fst (reordersSameVertices leftIn node) (snd (same node) member),
                   \member => fst (same node) (snd (reordersSameVertices leftIn node) member)) ))
      (reorderFromDistinctVertices rosterL (selectedWord right) uniqueL (reordersUnique rightIn uniqueR)
        (\node => (\member => fst (reordersSameVertices rightIn node) (fst (same node) member),
                   \member => snd (same node) (snd (reordersSameVertices rightIn node) member)) ))
      where
        0 finish : Reorders rosterR (selectedWord left) -> Reorders rosterL (selectedWord right) -> selectedWord left = selectedWord right
        finish leftOverRight rightOverLeft = antisymmetricWord
          (preferredAmongChecked left (selectedWord right) (occurrenceEnumerationCovers rightOverLeft)
            (trans (agree (selectedWord right) rightOverLeft rightIn) (actuallyChecked right)))
          (preferredAmongChecked right (selectedWord left) (occurrenceEnumerationCovers leftOverRight)
            (trans (sym (agree (selectedWord left) leftIn leftOverRight)) (actuallyChecked left)))

private
0 mapInsertion : (f : Nat -> Nat) -> {x : Nat} -> {xs, ys : List Nat} ->
  InsertOccurrence x xs ys -> InsertOccurrence (f x) (map f xs) (map f ys)
mapInsertion f OccurrenceFirst = OccurrenceFirst
mapInsertion f (OccurrenceLater later) = OccurrenceLater (mapInsertion f later)

export
0 mapOccurrencePermutation : (f : Nat -> Nat) -> {xs, ys : List Nat} ->
  Reorders xs ys -> Reorders (map f xs) (map f ys)
mapOccurrencePermutation f EmptyReorder = EmptyReorder
mapOccurrencePermutation f (InsertReorder rest insert) = InsertReorder (mapOccurrencePermutation f rest) (mapInsertion f insert)

private
0 mapElemAt : (f : Nat -> Nat) -> {x : Nat} -> {xs : List Nat} -> Elem x xs -> Elem (f x) (map f xs)
mapElemAt f Here = Here
mapElemAt f (There later) = There (mapElemAt f later)

private
0 fromElemImage : (f : Nat -> Nat) -> (xs : List Nat) -> {n : Nat} -> Elem n (map f xs) ->
  (x : Nat ** (Elem x xs, f x = n))
fromElemImage f [] none = void (uninhabited none)
fromElemImage f (x :: _) Here = (x ** (Here, Refl))
fromElemImage f (_ :: xs) (There later) = case fromElemImage f xs later of
  (x ** (at, exact)) => (x ** (There at, exact))

||| A finite relabelling inverse only needs to be defined correctly on the
||| actual roster. Its numeric keys are the complete stable priority order.
public export
record StableIDPresentation (physical : List Nat) (encode, decode : Nat -> Nat) where
  constructor MkStableIDPresentation
  0 decodesID : (i : Nat) -> Elem i physical -> decode (encode i) = i

private
0 injectiveHere : {physical : List Nat} -> {encode, decode : Nat -> Nat} -> StableIDPresentation physical encode decode ->
  {x, y : Nat} -> Elem x physical -> Elem y physical -> encode x = encode y -> x = y
injectiveHere keys {x} {y} px py equal = trans (sym (decodesID keys x px))
  (trans (cong decode equal) (decodesID keys y py))

private
0 uniqueMapped : (roster : List Nat) -> (encode, decode : Nat -> Nat) ->
  StableIDPresentation roster encode decode -> UniqueKeys roster -> UniqueKeys (map encode roster)
uniqueMapped [] encode decode keys UniqueNil = UniqueNil
uniqueMapped (head :: rest) encode decode keys (UniqueCons fresh unique) =
  UniqueCons headAbsent (uniqueMapped rest encode decode (MkStableIDPresentation (\i, at => decodesID keys i (There at))) unique)
  where
    0 headAbsent : Not (Elem (encode head) (map encode rest))
    headAbsent appears = case fromElemImage encode rest appears of
      (other ** (at, equal)) => fresh (replace {p = \i => Elem i rest} (injectiveHere keys (There at) Here equal) at)

private
0 decodeRoundTripWord : {roster : List Nat} -> {encode, decode : Nat -> Nat} -> StableIDPresentation roster encode decode ->
  (word : List Nat) -> ((i : Nat) -> Elem i word -> Elem i roster) -> map decode (map encode word) = word
decodeRoundTripWord keys [] contains = Refl
decodeRoundTripWord keys (head :: rest) contains = cong2 (::) (decodesID keys head (contains head Here))
  (decodeRoundTripWord keys rest (\i, at => contains i (There at)))

private
0 decodePermutation : (encode, decode : Nat -> Nat) -> (roster, word : List Nat) -> StableIDPresentation roster encode decode ->
  Reorders (map encode roster) word -> Reorders roster (map decode word)
decodePermutation encode decode roster word keys reorders =
  replace {p = \pool => Reorders pool (map decode word)} (decodeRoundTripWord keys roster (\_, at => at))
    (mapOccurrencePermutation decode reorders)

private
0 encodeRoundTripWord : (encode, decode : Nat -> Nat) -> (roster, word : List Nat) -> StableIDPresentation roster encode decode ->
  ((i : Nat) -> Elem i word -> Elem i (map encode roster)) -> map encode (map decode word) = word
encodeRoundTripWord encode decode roster [] keys contains = Refl
encodeRoundTripWord encode decode roster (head :: rest) keys contains = cong2 (::) (headRoundTrip (contains head Here))
  (encodeRoundTripWord encode decode roster rest keys (\id, at => contains id (There at)))
  where
    0 headRoundTrip : Elem head (map encode roster) -> encode (decode head) = head
    headRoundTrip belongs = case fromElemImage encode roster belongs of
      (x ** (at, exact)) => trans (cong (encode . decode) (sym exact)) (trans (cong encode (decodesID keys x at)) exact)

private
0 preferStableIDs : {encode : Nat -> Nat} -> {a, b : Nat} -> Prefer encode a b -> Prefer id (encode a) (encode b)
preferStableIDs (LowerRank sooner) = LowerRank sooner
preferStableIDs (EarlierID tied _) = EarlierID tied (replace {p = LTE _} tied reflexive)

private
0 lexOnStableIDs : {roster : List Nat} -> {encode, decode : Nat -> Nat} -> StableIDPresentation roster encode decode ->
  {l, r : List Nat} -> ((i : Nat) -> Elem i l -> Elem i roster) -> ((i : Nat) -> Elem i r -> Elem i roster) ->
  LexPriority encode l r -> LexPriority id (map encode l) (map encode r)
lexOnStableIDs keys left right EndPriority = EndPriority
lexOnStableIDs keys left right (SamePriorityHead later) = SamePriorityHead
  (lexOnStableIDs keys (\_, at => left _ (There at)) (\_, at => right _ (There at)) later)
lexOnStableIDs keys left right (BetterPriorityHead distinct earlier) = BetterPriorityHead
  (\equal => distinct (injectiveHere keys (left _ Here) (right _ Here) equal)) (preferStableIDs earlier)

private
0 liftSelectedToStableIDs : {valid : List Nat -> Type} -> {check : (ids : List Nat) -> Maybe (valid ids)} ->
  (roster : List Nat) -> (encode, decode : Nat -> Nat) -> StableIDPresentation roster encode decode ->
  (original : LeastCheckedWord encode valid check (allOccurrenceOrders roster)) ->
  (lifted : LeastCheckedWord id (valid . map decode) (\ids => check (map decode ids)) (allOccurrenceOrders (map encode roster)) **
    selectedWord lifted = map encode (selectedWord original))
liftSelectedToStableIDs {valid} {check} roster encode decode keys original = (MkLeastCheckedWord (map encode (selectedWord original))
  (replace {p = valid} (sym roundTrip) (selectedWitness original))
  (occurrenceEnumerationCovers (mapOccurrencePermutation encode picked))
  (replace {p = \word => isJust (check word) = True} (sym roundTrip) (actuallyChecked original)) minimal ** Refl)
  where
    0 picked : Reorders roster (selectedWord original)
    picked = occurrenceEnumerationSound roster (enumerated original)

    0 roundTrip : map decode (map encode (selectedWord original)) = selectedWord original
    roundTrip = decodeRoundTripWord keys (selectedWord original) (\i => snd (reordersSameVertices picked i))

    0 minimal : (other : List Nat) -> Elem other (allOccurrenceOrders (map encode roster)) ->
      isJust (check (map decode other)) = True -> LexPriority id (map encode (selectedWord original)) other
    minimal other member admitted = justify (occurrenceEnumerationSound (map encode roster) member)
      where
        0 justify : Reorders (map encode roster) other -> LexPriority id (map encode (selectedWord original)) other
        justify ordered = walk (decodePermutation encode decode roster other keys ordered)
          where
            0 walk : Reorders roster (map decode other) -> LexPriority id (map encode (selectedWord original)) other
            walk decoded = replace {p = LexPriority id (map encode (selectedWord original))}
              (encodeRoundTripWord encode decode roster other keys (\i => snd (reordersSameVertices ordered i)))
              (lexOnStableIDs keys (\i => snd (reordersSameVertices picked i)) (\i => snd (reordersSameVertices decoded i))
                (preferredAmongChecked original (map decode other) (occurrenceEnumerationCovers decoded) admitted))

||| Equality of checked words after actual reindexing, not equality of two
||| minimizations with the same physical tie IDs. The two native languages
||| may use differently ordered rosters, different decoders and different
||| native proof objects. The premises here are exactly the interface laws
||| to be established by a concrete pair of input projections.
export
0 checkedChoiceUnderStableReindex : {validL, validR : List Nat -> Type} ->
  {checkL : (ids : List Nat) -> Maybe (validL ids)} -> {checkR : (ids : List Nat) -> Maybe (validR ids)} ->
  (rosterL, rosterR : List Nat) -> (encodeL, decodeL, encodeR, decodeR : Nat -> Nat) ->
  (keysL : StableIDPresentation rosterL encodeL decodeL) -> (keysR : StableIDPresentation rosterR encodeR decodeR) ->
  UniqueKeys rosterL -> UniqueKeys rosterR -> SameVertices (map encodeL rosterL) (map encodeR rosterR) ->
  ((ids : List Nat) -> Reorders (map encodeL rosterL) ids -> Reorders (map encodeR rosterR) ids ->
    isJust (checkL (map decodeL ids)) = isJust (checkR (map decodeR ids))) ->
  (left : LeastCheckedWord encodeL validL checkL (allOccurrenceOrders rosterL)) ->
  (right : LeastCheckedWord encodeR validR checkR (allOccurrenceOrders rosterR)) ->
  map encodeL (selectedWord left) = map encodeR (selectedWord right)
checkedChoiceUnderStableReindex rosterL rosterR encodeL decodeL encodeR decodeR keysL keysR uniqueL uniqueR same agree left right =
  case liftSelectedToStableIDs rosterL encodeL decodeL keysL left of
    (stableL ** atL) => case liftSelectedToStableIDs rosterR encodeR decodeR keysR right of
      (stableR ** atR) => trans (sym atL) (trans
        (checkedChoiceFromSameStableInputs (map encodeL rosterL) (map encodeR rosterR)
          (uniqueMapped rosterL encodeL decodeL keysL uniqueL) (uniqueMapped rosterR encodeR decodeR keysR uniqueR)
          same agree stableL stableR) atR)
