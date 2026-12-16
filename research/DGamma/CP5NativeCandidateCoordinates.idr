module DGamma.CP5NativeCandidateCoordinates

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5FiniteNameExtensionSpike
import DGamma.CP5NativeCandidateBirths
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

public export
birthPairOwners : {name : Type} -> (RegistrationGeneration name, RegistrationGeneration name) -> (name, name)
birthPairOwners (left, right) = (generationName left, generationName right)

public export
record FiniteBirthCoordinates {name : Type} (pairs : List (RegistrationGeneration name, RegistrationGeneration name)) where
  constructor MkFiniteBirthCoordinates
  birthRawMap : NameBijection name
  birthStampMap : RegistrationGenerationBijection name
  0 stampPairForward : (a, b : RegistrationGeneration name) -> Elem (a, b) pairs -> generationForward birthStampMap a = b
  0 rawPairForward : (a, b : RegistrationGeneration name) -> Elem (a, b) pairs -> renameForward birthRawMap (generationName a) = generationName b

private
0 uniqueLift : {a, b, c : Type} -> (outer : b -> c) -> (inner : a -> b) -> (rows : List a) ->
  UniqueKeys (map (outer . inner) rows) -> UniqueKeys (map inner rows)
uniqueLift outer inner [] UniqueNil = UniqueNil
uniqueLift outer inner (head :: rest) (UniqueCons fresh unique) =
  UniqueCons (fresh . projected rest) (uniqueLift outer inner rest unique)
  where
    0 projected : {seen : b} -> (tail : List a) -> Elem seen (map inner tail) -> Elem (outer seen) (map (outer . inner) tail)
    projected (_ :: _) Here = Here
    projected (_ :: xs) (There later) = There (projected xs later)

private
0 mapOwnerColumns : {name : Type} -> (rows : List (RegistrationGeneration name, RegistrationGeneration name)) ->
  (map fst (map birthPairOwners rows) = map (generationName . fst) rows,
   map snd (map birthPairOwners rows) = map (generationName . snd) rows)
mapOwnerColumns [] = (Refl, Refl)
mapOwnerColumns ((left, right) :: rows) = case mapOwnerColumns rows of
  (l, r) => (cong (generationName left ::) l, cong (generationName right ::) r)

||| A finite pairing of the physical birth rows extends simultaneously to
||| the two bijections needed by the native Lemma-56 proof. Literal root
||| pairs fix their raw names; moved slot ordinals do not fix stamps.
export
0 extendCandidateBirthPairs : {name : Type} -> (ne : DecEq name) ->
  (rows : List (RegistrationGeneration name, RegistrationGeneration name)) ->
  UniqueKeys (map fst (map birthPairOwners rows)) -> UniqueKeys (map snd (map birthPairOwners rows)) -> FiniteBirthCoordinates rows
extendCandidateBirthPairs {name} ne rows uniqueL uniqueR =
  case mapOwnerColumns rows of
    (left, right) => case extendFiniteNames ne (map birthPairOwners rows) uniqueL uniqueR of
      MkFiniteNameExtension raw extendsRaw _ =>
        case extendFiniteNames (the (DecEq (RegistrationGeneration name)) %search) rows
          (uniqueLift generationName fst rows (replace {p = UniqueKeys} left uniqueL))
          (uniqueLift generationName snd rows (replace {p = UniqueKeys} right uniqueR)) of
            MkFiniteNameExtension stamps extendsStamp _ => MkFiniteBirthCoordinates raw
              (MkRegistrationGenerationBijection (renameForward stamps) (renameBackward stamps)
                (renameLeftInverse stamps) (renameRightInverse stamps)) extendsStamp
              (\a, b, member => extendsRaw (generationName a) (generationName b) (elemMap birthPairOwners member))

private
0 takeColumn : {a, b : Type} -> (column : a -> b) -> (rows : List a) -> {x : b} -> Elem x (map column rows) ->
  (row : a ** (Elem row rows, column row = x))
takeColumn column (_ :: _) Here = (_ ** (Here, Refl))
takeColumn column (_ :: rest) (There later) = case takeColumn column rest later of
  (row ** (found, exact)) => (row ** (There found, exact))

||| Coverage of the actual birth locations by the finite pair list makes
||| the chosen stamp and raw-name maps coherent in both directions. No
||| agreement on names outside the historical roster is needed.
export
0 candidateCoordinateReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  (rows : List (RegistrationGeneration name, RegistrationGeneration name)) -> (coords : FiniteBirthCoordinates rows) ->
  ((actor : name) -> (parent : Parent name) -> (component : Component key value world error) ->
    (born : LocatedActionOccurrence (OInsert actor parent component) left) -> Elem (locatedRegistrationGeneration born) (map fst rows)) ->
  ((actor : name) -> (parent : Parent name) -> (component : Component key value world error) ->
    (born : LocatedActionOccurrence (OInsert actor parent component) right) -> Elem (locatedRegistrationGeneration born) (map snd rows)) ->
  (BirthOwnerCoordinates left (renameForward (birthRawMap coords)) (generationForward (birthStampMap coords)),
   BirthOwnerCoordinates right (renameBackward (birthRawMap coords)) (generationBackward (birthStampMap coords)))
candidateCoordinateReadback {name} {key} {world} {error} {value} {left} {right} rows coords coveredL coveredR = (leftLaw, rightLaw)
  where
    0 leftAt : (p : RegistrationGeneration name) -> (q : RegistrationGeneration name) -> Elem (p, q) rows ->
      generationName (generationForward (birthStampMap coords) p) = renameForward (birthRawMap coords) (generationName p)
    leftAt p q member = trans (cong generationName (stampPairForward coords p q member)) (sym (rawPairForward coords p q member))

    0 rightAt : (p : RegistrationGeneration name) -> (q : RegistrationGeneration name) -> Elem (p, q) rows ->
      generationName (generationBackward (birthStampMap coords) q) = renameBackward (birthRawMap coords) (generationName q)
    rightAt p q member = trans
      (cong generationName (trans (cong (generationBackward (birthStampMap coords)) (sym (stampPairForward coords p q member)))
        (generationLeftInverse (birthStampMap coords) p)))
      (sym (trans (cong (renameBackward (birthRawMap coords)) (sym (rawPairForward coords p q member)))
        (renameLeftInverse (birthRawMap coords) (generationName p))))

    0 leftLaw : BirthOwnerCoordinates left (renameForward (birthRawMap coords)) (generationForward (birthStampMap coords))
    leftLaw actor parent component born = case takeColumn fst rows (coveredL actor parent component born) of
      ((p, q) ** (member, exact)) => replace
        {p = \stamp => generationName (generationForward (birthStampMap coords) stamp) = renameForward (birthRawMap coords) (generationName stamp)}
        exact (leftAt p q member)

    0 rightLaw : BirthOwnerCoordinates right (renameBackward (birthRawMap coords)) (generationBackward (birthStampMap coords))
    rightLaw actor parent component born = case takeColumn snd rows (coveredR actor parent component born) of
      ((p, q) ** (member, exact)) => replace
        {p = \stamp => generationName (generationBackward (birthStampMap coords) stamp) = renameBackward (birthRawMap coords) (generationName stamp)}
        exact (rightAt p q member)
