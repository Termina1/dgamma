module DGamma.CP5O19StableAlignmentSpike

import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The ordered projection forgets free actors, not the relative order of
||| bearing actors. The actual external action word is a different invariant.
public export
bearingOrder : {a : Type} -> (a -> Bool) -> List a -> List a
bearingOrder marked [] = []
bearingOrder marked (x :: xs) = if marked x then x :: bearingOrder marked xs else bearingOrder marked xs

||| This is a list-level swap, not an operational diamond. The prefix/suffix
||| are literal, and there is no constructor that exchanges two marked items.
public export
data StableExchange : {a : Type} -> (a -> Bool) -> List a -> List a -> Type where
  ExchangeFree : {a : Type} -> {marked : a -> Bool} ->
    (front : List a) -> (left, right : a) -> (back : List a) ->
    (0 allowed : Either (marked left = False) (marked right = False)) ->
    StableExchange marked (front ++ (left :: right :: back))
      (front ++ (right :: left :: back))

public export
data StablePath : {a : Type} -> (a -> Bool) -> List a -> List a -> Type where
  AlignmentDone : {a : Type} -> {marked : a -> Bool} -> {items : List a} ->
    StablePath marked items items
  AlignmentNext : {a : Type} -> {marked : a -> Bool} -> {source, middle, goal : List a} ->
    StableExchange marked source middle -> StablePath marked middle goal ->
    StablePath marked source goal

export
underFixedHead : {a : Type} -> {marked : a -> Bool} -> {source, goal : List a} ->
  (head : a) -> StablePath marked source goal -> StablePath marked (head :: source) (head :: goal)
underFixedHead head AlignmentDone = AlignmentDone
underFixedHead head (AlignmentNext (ExchangeFree front left right back allowed) rest) =
  AlignmentNext (ExchangeFree (head :: front) left right back allowed) (underFixedHead head rest)

export
continueAlignment : {a : Type} -> {marked : a -> Bool} -> {source, middle, goal : List a} ->
  StablePath marked source middle -> StablePath marked middle goal -> StablePath marked source goal
continueAlignment AlignmentDone next = next
continueAlignment (AlignmentNext step rest) next = AlignmentNext step (continueAlignment rest next)

export
0 bearingConsFree : {a : Type} -> (marked : a -> Bool) -> (x : a) -> (xs : List a) ->
  marked x = False -> bearingOrder marked (x :: xs) = bearingOrder marked xs
bearingConsFree marked x xs eq = rewrite eq in Refl

export
0 bearingConsMarked : {a : Type} -> (marked : a -> Bool) -> (x : a) -> (xs : List a) ->
  marked x = True -> bearingOrder marked (x :: xs) = x :: bearingOrder marked xs
bearingConsMarked marked x xs eq = rewrite eq in Refl

export
markCases : (seen : Bool) -> Either (seen = False) (seen = True)
markCases False = Left Refl
markCases True = Right Refl

export
0 bearingMemberSource : {a : Type} -> {x : a} -> (marked : a -> Bool) ->
  (items : List a) -> Elem x (bearingOrder marked items) -> Elem x items
bearingMemberSource marked [] member = absurd member
bearingMemberSource {x} marked (y :: ys) member =
  case markCases (marked y) of
    Left free => There (bearingMemberSource marked ys (replace {p = Elem x} (bearingConsFree marked y ys free) member))
    Right bearing => case replace {p = Elem x} (bearingConsMarked marked y ys bearing) member of
      Here => Here
      There later => There (bearingMemberSource marked ys later)

export
0 bearingCongTail : {a : Type} -> (marked : a -> Bool) -> (x : a) ->
  {xs, ys : List a} -> (0 eq : bearingOrder marked xs = bearingOrder marked ys) ->
  bearingOrder marked (x :: xs) = bearingOrder marked (x :: ys)
bearingCongTail marked x {xs} {ys} eq =
  case markCases (marked x) of
    Left free => trans (bearingConsFree marked x xs free)
      (trans eq (sym (bearingConsFree marked x ys free)))
    Right bearing => trans (bearingConsMarked marked x xs bearing)
      (trans (cong (x ::) eq) (sym (bearingConsMarked marked x ys bearing)))

export
0 exchangeBearingOrder : {a : Type} -> {marked : a -> Bool} -> {source, goal : List a} ->
  StableExchange marked source goal -> bearingOrder marked source = bearingOrder marked goal
exchangeBearingOrder {marked} (ExchangeFree [] left right back (Left free)) =
  trans (bearingConsFree marked left (right :: back) free)
    (bearingCongTail marked right {xs = back} {ys = left :: back} (sym (bearingConsFree marked left back free)))
exchangeBearingOrder {marked} (ExchangeFree [] left right back (Right free)) =
  trans (bearingCongTail marked left {xs = right :: back} {ys = back} (bearingConsFree marked right back free))
    (sym (bearingConsFree marked right (left :: back) free))
exchangeBearingOrder {marked} (ExchangeFree (x :: front) left right back allowed) =
  bearingCongTail marked x {xs = front ++ (left :: right :: back)} {ys = front ++ (right :: left :: back)}
    (exchangeBearingOrder (ExchangeFree front left right back allowed))

export
0 pathBearingOrder : {a : Type} -> {marked : a -> Bool} -> {source, goal : List a} ->
  StablePath marked source goal -> bearingOrder marked source = bearingOrder marked goal
pathBearingOrder AlignmentDone = Refl
pathBearingOrder (AlignmentNext step rest) = trans (exchangeBearingOrder step) (pathBearingOrder rest)

public export
data UniqueActors : {a : Type} -> List a -> Type where
  EmptyActors : {a : Type} -> UniqueActors {a} []
  DistinctActor : {a : Type} -> {x : a} -> {xs : List a} ->
    (0 absent : Not (Elem x xs)) -> (0 remaining : UniqueActors xs) -> UniqueActors (x :: xs)

0 dropExposesMember : {a : Type} -> {x, y : a} -> (source : List a) ->
  (pos : Elem x source) -> Elem y (dropElem source pos) -> Elem y source
dropExposesMember (_ :: _) Here member = There member
dropExposesMember (_ :: _) (There _) Here = Here
dropExposesMember (_ :: tail) (There pos) (There member) = There (dropExposesMember tail pos member)

0 otherActorSurvives : {a : Type} -> {x, y : a} -> (source : List a) ->
  (pos : Elem x source) -> Not (y = x) -> Elem y source -> Elem y (dropElem source pos)
otherActorSurvives (_ :: _) Here distinct Here = void (distinct Refl)
otherActorSurvives (_ :: _) Here distinct (There later) = later
otherActorSurvives (_ :: _) (There _) distinct Here = Here
otherActorSurvives (_ :: tail) (There pos) distinct (There later) =
  There (otherActorSurvives tail pos distinct later)

0 dropKeepsUnique : {a : Type} -> {x : a} -> (source : List a) ->
  (pos : Elem x source) -> UniqueActors source -> UniqueActors (dropElem source pos)
dropKeepsUnique (_ :: _) Here (DistinctActor absent unique) = unique
dropKeepsUnique (_ :: tail) (There pos) (DistinctActor absent unique) =
  DistinctActor (\member => absent (dropExposesMember tail pos member)) (dropKeepsUnique tail pos unique)

||| Select an actual `Elem` and bubble it left across its residual prefix.
||| If the selected item is bearing, its name must lead the ordered bearing
||| projection. An earlier bearing item would therefore be a duplicate.
export
bubbleStable : {a : Type} -> (marked : a -> Bool) -> (x : a) ->
  (items : List a) -> (pos : Elem x items) -> (0 unique : UniqueActors items) ->
  {0 laterBearing : List a} ->
  Either (marked x = False) (bearingOrder marked items = x :: laterBearing) ->
  StablePath marked items (x :: dropElem items pos)
bubbleStable marked x (_ :: _) Here unique canLead = AlignmentDone
bubbleStable marked x (y :: ys) (There pos) (DistinctActor absent unique) (Left free) =
  continueAlignment (underFixedHead y (bubbleStable marked x ys pos unique {laterBearing} (Left free)))
    (AlignmentNext (ExchangeFree [] y x (dropElem ys pos) (Right free)) AlignmentDone)
bubbleStable marked x (y :: ys) (There pos) (DistinctActor absent unique) (Right firstBearing) =
  case markCases (marked y) of
    Left free => continueAlignment
      (underFixedHead y (bubbleStable marked x ys pos unique
        (Right (trans (sym (bearingConsFree marked y ys free)) firstBearing))))
      (AlignmentNext (ExchangeFree [] y x (dropElem ys pos) (Left free)) AlignmentDone)
    Right bearing => void (absent (replace {p = \n => Elem n ys}
      (sym (fst (consInjective (trans (sym (bearingConsMarked marked y ys bearing)) firstBearing)))) pos))

0 dropCommonBearingHead : {a : Type} -> (marked : a -> Bool) -> (x : a) -> (xs, ys : List a) ->
  bearingOrder marked (x :: xs) = bearingOrder marked (x :: ys) ->
  bearingOrder marked xs = bearingOrder marked ys
dropCommonBearingHead marked x xs ys eq = case markCases (marked x) of
  Left free => trans (sym (bearingConsFree marked x xs free))
    (trans eq (bearingConsFree marked x ys free))
  Right bearing => snd (consInjective (trans (sym (bearingConsMarked marked x xs bearing))
    (trans eq (bearingConsMarked marked x ys bearing))))

chooseStableHead : {a : Type} -> (marked : a -> Bool) -> (x : a) -> (source, goalTail : List a) ->
  (0 same : bearingOrder marked source = bearingOrder marked (x :: goalTail)) ->
  Either (marked x = False) (bearingOrder marked source = x :: bearingOrder marked goalTail)
chooseStableHead marked x source goalTail same = case markCases (marked x) of
  Left free => Left free
  Right bearing => Right (trans same (bearingConsMarked marked x goalTail bearing))

0 dropExcludesSelected : {a : Type} -> {x : a} -> (source : List a) ->
  (pos : Elem x source) -> UniqueActors source -> Not (Elem x (dropElem source pos))
dropExcludesSelected (_ :: _) Here (DistinctActor absent unique) member = absent member
dropExcludesSelected (_ :: _) (There pos) (DistinctActor absent unique) Here = absent pos
dropExcludesSelected (_ :: tail) (There pos) (DistinctActor absent unique) (There later) =
  dropExcludesSelected tail pos unique later

||| Stable alignment of any two unique permutations. `DecEq` locates the
||| next target head, not an arbitrary ordering on identifiers. Recursion
||| decreases the target spine; bubbling decreases the selected position.
export
alignStable : {a : Type} -> (idEq : DecEq a) -> (marked : a -> Bool) ->
  (source, goal : List a) -> (0 sourceUnique : UniqueActors source) ->
  (0 goalUnique : UniqueActors goal) ->
  (0 toGoal : (x : a) -> Elem x source -> Elem x goal) ->
  (0 fromGoal : (x : a) -> Elem x goal -> Elem x source) ->
  (0 sameProjection : bearingOrder marked source = bearingOrder marked goal) ->
  StablePath marked source goal
alignStable idEq marked [] [] sourceUnique goalUnique toGoal fromGoal sameProjection = AlignmentDone
alignStable idEq marked (y :: ys) [] sourceUnique goalUnique toGoal fromGoal sameProjection =
  void (absurd (toGoal y Here))
alignStable idEq marked source (x :: xs) sourceUnique (DistinctActor absent goalUnique) toGoal fromGoal sameProjection =
  case isElem @{idEq} x source of
    No missing => void (missing (fromGoal x Here))
    Yes pos => continueAlignment
      (bubbleStable marked x source pos sourceUnique (chooseStableHead marked x source xs sameProjection))
      (underFixedHead x (alignStable idEq marked (dropElem source pos) xs
        (dropKeepsUnique source pos sourceUnique) goalUnique
        (\y, stillIn => case toGoal y (dropExposesMember source pos stillIn) of
          Here => void (dropExcludesSelected source pos sourceUnique stillIn)
          There later => later)
        (\y, inGoal => otherActorSurvives source pos
          (\same => absent (replace {p = \n => Elem n xs} same inGoal)) (fromGoal y (There inGoal)))
        (dropCommonBearingHead marked x (dropElem source pos) xs
          (trans (sym (pathBearingOrder (bubbleStable marked x source pos sourceUnique
            (chooseStableHead marked x source xs sameProjection)))) sameProjection))))

||| Structural uniqueness of paths *to a particular actor* in a duplicate-free
||| list, not proof irrelevance for arbitrary dependent witnesses.
export
0 uniqueActorMember : {a : Type} -> {x : a} -> {items : List a} ->
  UniqueActors items -> (first, second : Elem x items) -> first = second
uniqueActorMember (DistinctActor absent unique) Here Here = Refl
uniqueActorMember (DistinctActor absent unique) Here (There later) = void (absent later)
uniqueActorMember (DistinctActor absent unique) (There later) Here = void (absent later)
uniqueActorMember (DistinctActor absent unique) (There first) (There second) =
  cong There (uniqueActorMember unique first second)

public export
alignmentLength : {a : Type} -> {marked : a -> Bool} -> {source, goal : List a} ->
  StablePath marked source goal -> Nat
alignmentLength AlignmentDone = Z
alignmentLength (AlignmentNext step tail) = S (alignmentLength tail)

export
0 uniqueAdjacentActors : {a : Type} -> (prior : List a) -> (left, right : a) -> (later : List a) ->
  UniqueActors (prior ++ (left :: right :: later)) -> Not (left = right)
uniqueAdjacentActors [] left right later (DistinctActor absent unique) same = absent (replace {p = \n => Elem n (right :: later)} (sym same) Here)
uniqueAdjacentActors (head :: rest) left right later (DistinctActor absent unique) same =
  uniqueAdjacentActors rest left right later unique same

export
0 bubbleSecondFreeIsOne : {a : Type} -> (marked : a -> Bool) -> (first, next : a) -> (rest : List a) ->
  (0 unique : UniqueActors (first :: next :: rest)) -> (0 free : marked next = False) ->
  alignmentLength (bubbleStable marked next (first :: next :: rest) (There Here) unique {laterBearing = []} (Left free)) = 1
bubbleSecondFreeIsOne marked first next rest (DistinctActor absent unique) free = Refl
