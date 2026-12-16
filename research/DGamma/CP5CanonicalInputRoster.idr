module DGamma.CP5CanonicalInputRoster

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5L3R13ControlHead
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13PacketRow
import DGamma.CP5L3R13ReadControlPacket
import DGamma.CP5L3R13ReifyControlPacket
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

private
RawControl : Type -> Type
RawControl name = (Nat, Bool, RegistrationGeneration name)

private
0 splitHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (site : Nat) -> (live : GenerationEnvironment name) ->
  (cut : SystemState name key value world error) -> (action : Action name key value world error) ->
  Either (l3r13ControlHead ne site live cut action = [])
    (row : (Bool, RegistrationGeneration name) ** l3r13ControlHead ne site live cut action = [(site, row)])
splitHead {name} {key} {world} {error} {value} ne site live cut action = inspect action
  where
    0 result : Action name key value world error -> Type
    result a = Either (l3r13ControlHead ne site live cut a = [])
      (row : (Bool, RegistrationGeneration name) ** l3r13ControlHead ne site live cut a = [(site, row)])

    0 atGeneration : (kind : Bool) -> (n : name) -> (fiber : Fiber name key value world error) ->
      lookupFiber @{ne} n (registry cut) = Just fiber ->
      (parent : name) -> fiberParent fiber = ChildOf parent ->
      (seen : Maybe (RegistrationGeneration name)) -> lookupCurrentGeneration @{ne} n live = seen ->
      result (generatedOrchestrationAction name key world error value kind n)
    atGeneration False n fiber found parent child Nothing same = Left (rewrite found in rewrite child in rewrite same in Refl)
    atGeneration True n fiber found parent child Nothing same = Left (rewrite found in rewrite child in rewrite same in Refl)
    atGeneration False n fiber found parent child (Just stamp) same = Right ((False, stamp) ** (rewrite found in rewrite child in rewrite same in Refl))
    atGeneration True n fiber found parent child (Just stamp) same = Right ((True, stamp) ** (rewrite found in rewrite child in rewrite same in Refl))

    0 atParent : (kind : Bool) -> (n : name) -> (fiber : Fiber name key value world error) ->
      lookupFiber @{ne} n (registry cut) = Just fiber -> (seen : Parent name) -> fiberParent fiber = seen ->
      result (generatedOrchestrationAction name key world error value kind n)
    atParent False n fiber found Root same = Left (rewrite found in rewrite same in Refl)
    atParent True n fiber found Root same = Left (rewrite found in rewrite same in Refl)
    atParent kind n fiber found (ChildOf parent) same = atGeneration kind n fiber found parent same
      (lookupCurrentGeneration @{ne} n live) Refl

    0 atFiber : (kind : Bool) -> (n : name) -> (seen : Maybe (Fiber name key value world error)) ->
      lookupFiber @{ne} n (registry cut) = seen -> result (generatedOrchestrationAction name key world error value kind n)
    atFiber False n Nothing found = Left (rewrite found in Refl)
    atFiber True n Nothing found = Left (rewrite found in Refl)
    atFiber kind n (Just fiber) found = atParent kind n fiber found (fiberParent fiber) Refl

    0 inspect : (a : Action name key value world error) -> result a
    inspect (ORetire n) = atFiber False n (lookupFiber @{ne} n (registry cut)) Refl
    inspect (ORemove n) = atFiber True n (lookupFiber @{ne} n (registry cut)) Refl
    inspect (OInsert _ _ _) = Left Refl
    inspect (LBegin _) = Left Refl
    inspect (LAdvance _) = Left Refl
    inspect (LDivert _) = Left Refl
    inspect (LLeave _) = Left Refl
    inspect (LUnload _) = Left Refl

public export
data ByOrdinal : {a : Type} -> (at : a -> Nat) -> (floor : Nat) -> List a -> Type where
  NoOrdinals : {a : Type} -> {at : a -> Nat} -> {floor : Nat} -> ByOrdinal at floor []
  NextOrdinal : {a : Type} -> {at : a -> Nat} -> {floor : Nat} -> {head : a} -> {tail : List a} ->
    LTE floor (at head) -> ByOrdinal at (S (at head)) tail -> ByOrdinal at floor (head :: tail)

export
0 weakenFloor : {a : Type} -> {at : a -> Nat} -> {floor, higher : Nat} -> {rows : List a} ->
  LTE floor higher -> ByOrdinal at higher rows -> ByOrdinal at floor rows
weakenFloor _ NoOrdinals = NoOrdinals
weakenFloor lower (NextOrdinal bound rest) = NextOrdinal (transitive lower bound) rest

private
0 ordinalBound : {a : Type} -> {at : a -> Nat} -> {floor : Nat} -> {rows : List a} -> {row : a} ->
  ByOrdinal at floor rows -> Elem row rows -> LTE floor (at row)
ordinalBound (NextOrdinal here _) Here = here
ordinalBound (NextOrdinal here rest) (There later) = transitive (lteSuccRight here) (ordinalBound rest later)

export
0 scannedOrdinals : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (site : Nat) -> (live : GenerationEnvironment name) ->
  {first, end : SystemState name key value world error} -> (tape : Transitions first end) ->
  ByOrdinal fst site (l3r13ControlRoster ne site live tape)
scannedOrdinals ne site live NoTransitions = NoOrdinals
scannedOrdinals ne site live (MoreTransitions {first} step rest) =
  prepend (splitHead ne site live first (transitionAction step))
    (scannedOrdinals ne (S site) (advanceGenerationEnvironment @{ne} site (transitionAction step) live) rest)
  where
    0 prepend : {later : List (RawControl name)} ->
      Either (l3r13ControlHead ne site live first (transitionAction step) = [])
        (row : (Bool, RegistrationGeneration name) **
          l3r13ControlHead ne site live first (transitionAction step) = [(site, row)]) ->
      ByOrdinal fst (S site) later ->
      ByOrdinal fst site (l3r13ControlHead ne site live first (transitionAction step) ++ later)
    prepend (Left absent) ordered = rewrite absent in weakenFloor (lteSuccRight reflexive) ordered
    prepend (Right (_ ** here)) ordered = rewrite here in NextOrdinal reflexive ordered

public export
data MatchedPositions : {a, b : Type} -> (a -> b -> Type) -> List a -> List b -> Type where
  EndPositions : {a, b : Type} -> {peer : a -> b -> Type} -> MatchedPositions peer [] []
  NextPosition : {a, b : Type} -> {peer : a -> b -> Type} -> {x : a} -> {y : b} ->
    {xs : List a} -> {ys : List b} -> peer x y -> MatchedPositions peer xs ys -> MatchedPositions peer (x :: xs) (y :: ys)

private
0 beforeHeadImpossible : {a : Type} -> {at : a -> Nat} -> {head, row : a} -> {tail : List a} ->
  ByOrdinal at (S (at head)) tail -> Elem row (head :: tail) -> Not (LT (at row) (at head))
beforeHeadImpossible _ Here early = succNotLTEpred early
beforeHeadImpossible ordered (There there) early =
  succNotLTEpred (transitive early (lteSuccLeft (ordinalBound ordered there)))

private
0 afterHeadInTail : {a : Type} -> {at : a -> Nat} -> {head, row : a} -> {tail : List a} ->
  LT (at head) (at row) -> Elem row (head :: tail) -> Elem row tail
afterHeadInTail later Here = void (succNotLTEpred later)
afterHeadInTail _ (There there) = there

||| An increasing bilateral occurrence match must match by projection
||| position. No equality on rows (or proof irrelevance of locations) is used.
export
0 orderedPairing : {a, b : Type} -> {atL : a -> Nat} -> {atR : b -> Nat} ->
  {xs : List a} -> {ys : List b} -> {floorL, floorR : Nat} ->
  (peer : a -> b -> Type) ->
  ({x, nextX : a} -> {y, nextY : b} -> peer x y -> peer nextX nextY -> LT (atL x) (atL nextX) -> LT (atR y) (atR nextY)) ->
  ({x, nextX : a} -> {y, nextY : b} -> peer x y -> peer nextX nextY -> LT (atR y) (atR nextY) -> LT (atL x) (atL nextX)) ->
  ByOrdinal atL floorL xs -> ByOrdinal atR floorR ys ->
  ({x : a} -> Elem x xs -> (y : b ** (Elem y ys, peer x y))) ->
  ({y : b} -> Elem y ys -> (x : a ** (Elem x xs, peer x y))) ->
  MatchedPositions peer xs ys
orderedPairing peer along back NoOrdinals NoOrdinals f g = EndPositions
orderedPairing peer along back NoOrdinals (NextOrdinal _ _) f g = case g Here of
  (_ ** (none, _)) => void (uninhabited none)
orderedPairing peer along back (NextOrdinal _ _) NoOrdinals f g = case f Here of
  (_ ** (none, _)) => void (uninhabited none)
orderedPairing {a} {b} {atL} {atR} peer along back (NextOrdinal {head = x} {tail = xs} _ ls)
  (NextOrdinal {head = y} {tail = ys} _ rs) f g = NextPosition headPeer
    (orderedPairing peer along back ls rs (tailForward headPeer) (tailBackward headPeer))
  where
    0 headPeer : peer x y
    headPeer = case f Here of
      (_ ** (Here, paired)) => paired
      (_ ** (There later, paired)) => case g Here of
        (_ ** (there, matched)) => void (beforeHeadImpossible ls there (back matched paired (ordinalBound rs later)))

    0 tailForward : peer x y -> {from : a} -> Elem from xs -> (to : b ** (Elem to ys, peer from to))
    tailForward head from = case f (There from) of
      (to ** (member, related)) => (to ** (afterHeadInTail {at = atR} (along head related (ordinalBound ls from)) member, related))

    0 tailBackward : peer x y -> {to : b} -> Elem to ys -> (from : a ** (Elem from xs, peer from to))
    tailBackward head to = case g (There to) of
      (from ** (member, related)) => (from ** (afterHeadInTail {at = atL} (back head related (ordinalBound rs to)) member, related))

private
0 ordinalIdentifiesRow : {a : Type} -> {at : a -> Nat} -> {floor : Nat} -> {rows : List a} -> {x, y : a} ->
  ByOrdinal at floor rows -> Elem x rows -> Elem y rows -> at x = at y -> x = y
ordinalIdentifiesRow (NextOrdinal _ _) Here Here same = Refl
ordinalIdentifiesRow {at} {x} (NextOrdinal _ rest) Here (There later) same =
  void (succNotLTEpred (replace {p = LTE (S (at x))} (sym same) (ordinalBound rest later)))
ordinalIdentifiesRow {at} {y} (NextOrdinal _ rest) (There later) Here same =
  void (succNotLTEpred (replace {p = LTE (S (at y))} same (ordinalBound rest later)))
ordinalIdentifiesRow (NextOrdinal _ rest) (There x) (There y) same = ordinalIdentifiesRow rest x y same

||| Position matching for the two actual control scans. The left-to-right
||| graph carries the occurrence from which A9 derives both kind and stamp.
public export
data PairedControl : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {renaming : RegistrationGenerationBijection name} ->
  (0 a9 : GeneratedOrchestrationMatched name key world error value ne left right renaming) ->
  (Nat, Bool, RegistrationGeneration name) -> (Nat, Bool, RegistrationGeneration name) -> Type where
  PairFromA9 : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {initial, endL, endR : SystemState name key value world error} ->
    {left : Transitions initial endL} -> {right : Transitions initial endR} -> {renaming : RegistrationGenerationBijection name} ->
    {0 a9 : GeneratedOrchestrationMatched name key world error value ne left right renaming} ->
    (0 event : LocatedGeneratedOrchestration name key world error value ne left) ->
    PairedControl a9 (l3r13PacketRow event) (l3r13PacketRow (generatedForward a9 event))

||| Read strict A9 as the actual chronological zip of both scans. The physical
||| ordinals are kept separately, so a canonical ID can be read at either source.
export
0 matchedGeneratedPositions : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {initial, endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) -> {renaming : RegistrationGenerationBijection name} ->
  (a9 : GeneratedOrchestrationMatched name key world error value ne left right renaming) ->
  MatchedPositions (PairedControl a9) (l3r13ControlRoster ne 0 [] left) (l3r13ControlRoster ne 0 [] right)
matchedGeneratedPositions {name} {key} {world} {error} {value} ne left right {renaming} a9 =
  orderedPairing {atL = fst} {atR = fst} (PairedControl a9) ordered reflected
    (scannedOrdinals ne 0 [] left) (scannedOrdinals ne 0 [] right) forward backward
  where
    0 ordered : {a, b, c, d : RawControl name} -> PairedControl a9 a b -> PairedControl a9 c d ->
      LT (fst a) (fst c) -> LT (fst b) (fst d)
    ordered (PairFromA9 a) (PairFromA9 b) earlier = generatedOrderPreserved a9 a b earlier

    0 reflected : {a, b, c, d : RawControl name} -> PairedControl a9 a b -> PairedControl a9 c d ->
      LT (fst b) (fst d) -> LT (fst a) (fst c)
    reflected (PairFromA9 a) (PairFromA9 b) earlier =
      replace {p = \first => LT first (locatedActionOrdinal (generatedOccurrence b))} (generatedLeftInverse a9 a)
        (replace {p = LT (locatedActionOrdinal (generatedOccurrence (generatedBackward a9 (generatedForward a9 a))))}
          (generatedLeftInverse a9 b)
          (generatedOrderReflected a9 (generatedForward a9 a) (generatedForward a9 b) earlier))

    0 forward : {row : RawControl name} -> Elem row (l3r13ControlRoster ne 0 [] left) ->
      (peer : RawControl name ** (Elem peer (l3r13ControlRoster ne 0 [] right), PairedControl a9 row peer))
    forward member = case l3r13ReifyControlPacket ne left member of
      (event ** Refl) => (_ ** (l3r13ReadControlPacket ne right (generatedForward a9 event), PairFromA9 event))

    0 backward : {row : RawControl name} -> Elem row (l3r13ControlRoster ne 0 [] right) ->
      (peer : RawControl name ** (Elem peer (l3r13ControlRoster ne 0 [] left), PairedControl a9 peer row))
    backward {row} member = case l3r13ReifyControlPacket ne right member of
      (event ** exact) => returnPeer (generatedBackward a9 event)
        (trans (generatedRightInverse a9 event) (cong fst exact))
      where
        0 returnPeer : (peer : LocatedGeneratedOrchestration name key world error value ne left) ->
          fst (l3r13PacketRow (generatedForward a9 peer)) = fst row ->
          (observed : RawControl name ** (Elem observed (l3r13ControlRoster ne 0 [] left), PairedControl a9 observed row))
        returnPeer peer same = (l3r13PacketRow peer ** (l3r13ReadControlPacket ne left peer,
          replace {p = PairedControl a9 (l3r13PacketRow peer)}
            (ordinalIdentifiesRow (scannedOrdinals ne 0 [] right)
              (l3r13ReadControlPacket ne right (generatedForward a9 peer)) member same) (PairFromA9 peer)))

public export
controlPayload : {name : Type} -> (RegistrationGeneration name -> RegistrationGeneration name) ->
  (Nat, Bool, RegistrationGeneration name) -> (Bool, RegistrationGeneration name)
controlPayload move (_, kind, stamp) = (kind, move stamp)

||| Chronological control inputs in a chosen generation namespace. Dropping
||| physical sites does not collapse repeated retirements: map keeps each slot.
public export
0 generatedControlProjection : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {initial, end : SystemState name key value world error} ->
  (RegistrationGeneration name -> RegistrationGeneration name) -> Transitions initial end ->
  List (Bool, RegistrationGeneration name)
generatedControlProjection ne move tape = map (controlPayload move) (l3r13ControlRoster ne 0 [] tape)

private
0 pairedPayload : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {renaming : RegistrationGenerationBijection name} ->
  (0 a9 : GeneratedOrchestrationMatched name key world error value ne left right renaming) ->
  {x, y : RawControl name} -> PairedControl a9 x y ->
  controlPayload (generationForward renaming) x = controlPayload id y
pairedPayload a9 (PairFromA9 event) = cong2 (,) (sym (generatedForwardKind a9 event)) (generatedForwardGeneration a9 event)

private
0 pairedPayloads : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {renaming : RegistrationGenerationBijection name} ->
  (0 a9 : GeneratedOrchestrationMatched name key world error value ne left right renaming) ->
  {xs, ys : List (RawControl name)} -> MatchedPositions (PairedControl a9) xs ys ->
  map (controlPayload (generationForward renaming)) xs = map (controlPayload id) ys
pairedPayloads a9 EndPositions = Refl
pairedPayloads {renaming} a9 (NextPosition pair rest) =
  cong2 (::) (pairedPayload {renaming} a9 pair) (pairedPayloads {renaming} a9 rest)

||| Strict A9 fixes the exact generated-control word modulo the accepted
||| birth-stamp correspondence, independently of the root-command word.
export
0 matchedGeneratedProjection : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {initial, endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) -> {renaming : RegistrationGenerationBijection name} ->
  (a9 : GeneratedOrchestrationMatched name key world error value ne left right renaming) ->
  generatedControlProjection ne (generationForward renaming) left = generatedControlProjection ne id right
matchedGeneratedProjection ne left right {renaming} a9 = pairedPayloads {renaming} a9 (matchedGeneratedPositions ne left right a9)

||| The two input chains used by canonical search. They are separate lists:
||| neither relation determines where a root input crosses a generated control.
export
0 matchedGuardInputWords : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {initial, endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  GeneratedOrchestrationMatched name key world error value ne left right (generatedGenerationBijection inputs) ->
  (rootProjection ne left = rootProjection ne right,
   generatedControlProjection ne (generationForward (generatedGenerationBijection inputs)) left =
   generatedControlProjection ne id right)
matchedGuardInputWords ne left right inputs a9 =
  (matchedRootProjection (sameExternalInputs inputs), matchedGeneratedProjection ne left right a9)

||| Order-free pairing of the actual scans, at the exact physical ordinals.
||| Payloads need not be unique (in particular Retire can occur twice):
||| the A9 inverse laws concern physical sites instead of payloads.
public export
record ControlSitePairing {name : Type} (mapping : RegistrationGenerationBijection name)
    (xs, ys : List (Nat, Bool, RegistrationGeneration name)) where
  constructor MkControlSitePairing
  0 controlToRight : (row : (Nat, Bool, RegistrationGeneration name)) -> Elem row xs -> (Nat, Bool, RegistrationGeneration name)
  0 controlToLeft : (row : (Nat, Bool, RegistrationGeneration name)) -> Elem row ys -> (Nat, Bool, RegistrationGeneration name)
  0 controlRightPresent : (row : (Nat, Bool, RegistrationGeneration name)) -> (present : Elem row xs) -> Elem (controlToRight row present) ys
  0 controlLeftPresent : (row : (Nat, Bool, RegistrationGeneration name)) -> (present : Elem row ys) -> Elem (controlToLeft row present) xs
  0 controlRightPayload : (row : (Nat, Bool, RegistrationGeneration name)) -> (present : Elem row xs) ->
    controlPayload (generationForward mapping) row = controlPayload id (controlToRight row present)
  0 controlLeftPayload : (row : (Nat, Bool, RegistrationGeneration name)) -> (present : Elem row ys) ->
    controlPayload (generationBackward mapping) row = controlPayload id (controlToLeft row present)

||| Recover the actual paired kind/current generation from A9 without any
||| use of the two discarded order laws.
export
0 pairedGeneratedSites : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {initial, endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) -> {mapping : RegistrationGenerationBijection name} ->
  GeneratedOrchestrationPaired name key world error value ne left right mapping ->
  ControlSitePairing mapping (l3r13ControlRoster ne 0 [] left) (l3r13ControlRoster ne 0 [] right)
pairedGeneratedSites {name} {key} {world} {error} {value} ne left right {mapping} a9 =
  MkControlSitePairing (\row, entry => DPair.fst (forward row entry)) (\row, entry => DPair.fst (backward row entry))
    (\row, entry => fst (DPair.snd (forward row entry))) (\row, entry => fst (DPair.snd (backward row entry)))
    (\row, entry => snd (DPair.snd (forward row entry))) (\row, entry => snd (DPair.snd (backward row entry)))
  where
    0 forward : (row : RawControl name) -> Elem row (l3r13ControlRoster ne 0 [] left) ->
      (peer : RawControl name ** (Elem peer (l3r13ControlRoster ne 0 [] right),
        controlPayload (generationForward mapping) row = controlPayload id peer))
    forward row entry = case l3r13ReifyControlPacket ne left entry of
      (event ** exact) => (l3r13PacketRow (pairedForward a9 event) **
        (l3r13ReadControlPacket ne right (pairedForward a9 event),
         trans (cong (controlPayload (generationForward mapping)) (sym exact))
           (cong2 (,) (sym (pairedForwardKind a9 event)) (pairedForwardGeneration a9 event))))

    0 backward : (row : RawControl name) -> Elem row (l3r13ControlRoster ne 0 [] right) ->
      (peer : RawControl name ** (Elem peer (l3r13ControlRoster ne 0 [] left),
        controlPayload (generationBackward mapping) row = controlPayload id peer))
    backward row entry = case l3r13ReifyControlPacket ne right entry of
      (event ** exact) => (l3r13PacketRow (pairedBackward a9 event) **
        (l3r13ReadControlPacket ne left (pairedBackward a9 event),
         trans (cong (controlPayload (generationBackward mapping)) (sym exact))
           (cong2 (,) (sym (pairedBackwardKind a9 event)) (pairedBackwardGeneration a9 event))))
