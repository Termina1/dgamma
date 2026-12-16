module DGamma.CP5FiniteNameExtensionSpike

import DGamma.Coeffects
import DGamma.CP3
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

swapRaw : {name : Type} -> (nameEq : DecEq name) -> (left, right, selected : name) -> name
swapRaw nameEq left right selected =
  case decEq @{nameEq} selected left of
    Yes _ => right
    No _ => case decEq @{nameEq} selected right of
      Yes _ => left
      No _ => selected

0 swapRawAtLeft : {name : Type} -> (nameEq : DecEq name) -> (left, right : name) ->
  swapRaw nameEq left right left = right
swapRawAtLeft nameEq left right with (decEq @{nameEq} left left)
  swapRawAtLeft nameEq left right | Yes same = Refl
  swapRawAtLeft nameEq left right | No absurdSame = void (absurdSame Refl)

0 swapRawAtRight : {name : Type} -> (nameEq : DecEq name) -> (left, right : name) ->
  swapRaw nameEq left right right = left
swapRawAtRight nameEq left right with (decEq @{nameEq} right left)
  swapRawAtRight nameEq left right | Yes same = same
  swapRawAtRight nameEq left right | No different with (decEq @{nameEq} right right)
    swapRawAtRight nameEq left right | No different | Yes same = Refl
    swapRawAtRight nameEq left right | No different | No absurdSame = void (absurdSame Refl)

0 swapRawOutside : {name : Type} -> (nameEq : DecEq name) -> (left, right, selected : name) ->
  Not (selected = left) -> Not (selected = right) -> swapRaw nameEq left right selected = selected
swapRawOutside nameEq left right selected notLeft notRight with (decEq @{nameEq} selected left)
  swapRawOutside nameEq left right selected notLeft notRight | Yes same = void (notLeft same)
  swapRawOutside nameEq left right selected notLeft notRight | No different with (decEq @{nameEq} selected right)
    swapRawOutside nameEq left right selected notLeft notRight | No different | Yes same = void (notRight same)
    swapRawOutside nameEq left right selected notLeft notRight | No different | No distinct = Refl

0 swapRawInvolutive : {name : Type} -> (nameEq : DecEq name) -> (left, right, selected : name) ->
  swapRaw nameEq left right (swapRaw nameEq left right selected) = selected
swapRawInvolutive nameEq left right selected =
  case decEq @{nameEq} selected left of
    Yes Refl => trans (cong (swapRaw nameEq left right) (swapRawAtLeft nameEq left right)) (swapRawAtRight nameEq left right)
    No different => case decEq @{nameEq} selected right of
      Yes Refl => trans (cong (swapRaw nameEq left right) (swapRawAtRight nameEq left right)) (swapRawAtLeft nameEq left right)
      No distinct => trans (cong (swapRaw nameEq left right) (swapRawOutside nameEq left right selected different distinct))
        (swapRawOutside nameEq left right selected different distinct)

0 renameForwardInjective : {name : Type} -> (renaming : NameBijection name) -> {left, right : name} ->
  renameForward renaming left = renameForward renaming right -> left = right
renameForwardInjective renaming {left} {right} same =
  trans (sym (renameLeftInverse renaming left))
    (trans (cong (renameBackward renaming) same) (renameLeftInverse renaming right))

||| The one fresh equation is established by exchanging the two target
||| names, while inverse laws compose with the transposition's involution.
0 retarget : {name : Type} -> (nameEq : DecEq name) ->
  NameBijection name -> (left, right : name) -> NameBijection name
retarget nameEq renaming left right =
  MkNameBijection (swapRaw nameEq left right . renameForward renaming)
    (renameBackward renaming . swapRaw nameEq left right)
    (\selected => trans (cong (renameBackward renaming)
      (swapRawInvolutive nameEq left right (renameForward renaming selected))) (renameLeftInverse renaming selected))
    (\selected => trans (cong (swapRaw nameEq left right)
      (renameRightInverse renaming (swapRaw nameEq left right selected))) (swapRawInvolutive nameEq left right selected))

||| A finite partial bijection extends without changing any name outside
||| BOTH lists. Include literal external names as identity pairs to protect
||| them from change. This constructs the name bijection used by Lemma 56;
||| it does not assert that a particular pair of traces has matching births.
public export
record FiniteNameExtension (name : Type) (pairs : List (name, name)) where
  constructor MkFiniteNameExtension
  chosenNames : NameBijection name
  0 extendsPairs : (source, target : name) -> Elem (source, target) pairs ->
    renameForward chosenNames source = target
  0 fixesOutsidePairs : (outside : name) -> Not (Elem outside (map fst pairs)) ->
    Not (Elem outside (map snd pairs)) -> renameForward chosenNames outside = outside

0 extendOnePair : {name : Type} -> (nameEq : DecEq name) ->
  (source, target : name) -> (pairs : List (name, name)) ->
  Not (Elem source (map fst pairs)) -> Not (Elem target (map snd pairs)) ->
  FiniteNameExtension name pairs -> FiniteNameExtension name ((source, target) :: pairs)
extendOnePair nameEq source target pairs sourceFresh targetFresh (MkFiniteNameExtension renaming matched fixed) =
  MkFiniteNameExtension (retarget nameEq renaming (renameForward renaming source) target) agree outsideFixed
  where
    0 agree : (left, right : name) -> Elem (left, right) ((source, target) :: pairs) ->
      swapRaw nameEq (renameForward renaming source) target (renameForward renaming left) = right
    agree _ _ Here = swapRawAtLeft nameEq (renameForward renaming source) target
    agree left right (There member) = trans
      (swapRawOutside nameEq (renameForward renaming source) target (renameForward renaming left)
        (\same => sourceFresh (replace {p = \point => Elem point (map fst pairs)}
          (renameForwardInjective renaming same) (elemMap fst member)))
        (\same => targetFresh (replace {p = \point => Elem point (map snd pairs)}
          (trans (sym (matched left right member)) same) (elemMap snd member))))
      (matched left right member)

    0 outsideFixed : (outside : name) -> Not (Elem outside (source :: map fst pairs)) ->
      Not (Elem outside (target :: map snd pairs)) ->
      swapRaw nameEq (renameForward renaming source) target (renameForward renaming outside) = outside
    outsideFixed outside absentSource absentTarget = trans
      (swapRawOutside nameEq (renameForward renaming source) target (renameForward renaming outside)
        (\same => absentSource (replace {p = \point => Elem point (source :: map fst pairs)}
          (sym (renameForwardInjective renaming same)) Here))
        (\same => absentTarget (replace {p = \point => Elem point (target :: map snd pairs)}
          (sym (trans (sym (fixed outside (absentSource . There) (absentTarget . There))) same)) Here)))
      (fixed outside (absentSource . There) (absentTarget . There))

||| Construct a bijection from an injective list of concrete source/target
||| pairs, with no arbitrary ordering on names or global choice of fresh name.
export
0 extendFiniteNames : {name : Type} -> (nameEq : DecEq name) ->
  (pairs : List (name, name)) -> UniqueKeys (map fst pairs) -> UniqueKeys (map snd pairs) ->
  FiniteNameExtension name pairs
extendFiniteNames nameEq [] UniqueNil UniqueNil =
  MkFiniteNameExtension identityNameBijection (\_, _, member => absurd member) (\_, _, _ => Refl)
extendFiniteNames nameEq ((source, target) :: pairs) (UniqueCons sourceFresh sources) (UniqueCons targetFresh targets) =
  extendOnePair nameEq source target pairs sourceFresh targetFresh (extendFiniteNames nameEq pairs sources targets)
