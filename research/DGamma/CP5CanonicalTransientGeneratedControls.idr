module DGamma.CP5CanonicalTransientGeneratedControls

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalTransientBirthOrder
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5L3R13ControlHead
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13PacketRow
import DGamma.CP5L3R13ReadControlPacket
import DGamma.CP5L3R13ReifyControlPacket
import DGamma.CP5L3R13ReifyScannedControl
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Nat
import Data.Nat.Order.Properties
import Decidable.Equality

%default total
%unbound_implicits off

public export
swapTransientBirthOrdinal : Nat -> Nat
swapTransientBirthOrdinal 1 = 6
swapTransientBirthOrdinal 6 = 1
swapTransientBirthOrdinal 2 = 5
swapTransientBirthOrdinal 5 = 2
swapTransientBirthOrdinal n = n

private
0 involutiveBirthOrdinal : (n : Nat) -> swapTransientBirthOrdinal (swapTransientBirthOrdinal n) = n
involutiveBirthOrdinal Z = Refl
involutiveBirthOrdinal (S Z) = Refl
involutiveBirthOrdinal (S (S Z)) = Refl
involutiveBirthOrdinal (S (S (S Z))) = Refl
involutiveBirthOrdinal (S (S (S (S Z)))) = Refl
involutiveBirthOrdinal (S (S (S (S (S Z))))) = Refl
involutiveBirthOrdinal (S (S (S (S (S (S Z)))))) = Refl
involutiveBirthOrdinal (S (S (S (S (S (S (S _))))))) = Refl

public export
swapTransientStamp : RegistrationGeneration Nat -> RegistrationGeneration Nat
swapTransientStamp (MkRegistrationGeneration actor ordinal) = MkRegistrationGeneration actor (swapTransientBirthOrdinal ordinal)

private
0 involutiveStamp : (stamp : RegistrationGeneration Nat) -> swapTransientStamp (swapTransientStamp stamp) = stamp
involutiveStamp (MkRegistrationGeneration actor ordinal) = cong (MkRegistrationGeneration actor) (involutiveBirthOrdinal ordinal)

public export
transientBirthBijection : RegistrationGenerationBijection Nat
transientBirthBijection = MkRegistrationGenerationBijection swapTransientStamp swapTransientStamp involutiveStamp involutiveStamp

private
swapControlOrdinal : Nat -> Nat
swapControlOrdinal 4 = 7
swapControlOrdinal 7 = 4
swapControlOrdinal 5 = 8
swapControlOrdinal 8 = 5
swapControlOrdinal n = n

private
0 involutiveControlOrdinal : (n : Nat) -> swapControlOrdinal (swapControlOrdinal n) = n
involutiveControlOrdinal Z = Refl
involutiveControlOrdinal (S Z) = Refl
involutiveControlOrdinal (S (S Z)) = Refl
involutiveControlOrdinal (S (S (S Z))) = Refl
involutiveControlOrdinal (S (S (S (S Z)))) = Refl
involutiveControlOrdinal (S (S (S (S (S Z))))) = Refl
involutiveControlOrdinal (S (S (S (S (S (S Z)))))) = Refl
involutiveControlOrdinal (S (S (S (S (S (S (S Z))))))) = Refl
involutiveControlOrdinal (S (S (S (S (S (S (S (S Z)))))))) = Refl
involutiveControlOrdinal (S (S (S (S (S (S (S (S (S _))))))))) = Refl

private
ControlRow : Type
ControlRow = (Nat, Bool, RegistrationGeneration Nat)

private
swapControlRow : ControlRow -> ControlRow
swapControlRow (ordinal, removal, stamp) = (swapControlOrdinal ordinal, removal, swapTransientStamp stamp)

private
0 rowsMapped : (packed : Bool) -> map swapControlRow (transientRows packed) = transientRows (not packed)
rowsMapped False = Refl
rowsMapped True = Refl

private
0 mapRowElem : {row : ControlRow} -> {xs : List ControlRow} -> Elem row xs -> Elem (swapControlRow row) (map swapControlRow xs)
mapRowElem Here = Here
mapRowElem (There later) = There (mapRowElem later)

private
0 swapRows : (packed : Bool) -> {row : ControlRow} -> Elem row (transientRows packed) ->
  Elem (swapControlRow row) (transientRows (not packed))
swapRows packed {row} member = replace {p = Elem (swapControlRow row)} (rowsMapped packed) (mapRowElem member)

private
OrderedPairTransport : ControlRow -> ControlRow -> Type
OrderedPairTransport first second = LT (fst first) (fst second) ->
  LT (swapControlOrdinal (fst first)) (swapControlOrdinal (fst second))

private
0 comesBefore : (a, b : Nat) -> lt (swapControlOrdinal a) (swapControlOrdinal b) = True ->
  LT a b -> LT (swapControlOrdinal a) (swapControlOrdinal b)
comesBefore a b yes _ = ltIsLT _ _ yes

private
0 comesNotBefore : (a, b : Nat) -> lt a b = False -> LT a b -> LT (swapControlOrdinal a) (swapControlOrdinal b)
comesNotBefore a b no earlier = void (notltIsNotLT _ _ no earlier)

private
0 controlOrderMatrix : (packed : Bool) -> All (\a => All (OrderedPairTransport a) (transientRows packed)) (transientRows packed)
controlOrderMatrix False =
  [[comesNotBefore 4 4 Refl, comesBefore 4 5 Refl, comesBefore 4 11 Refl, comesBefore 4 12 Refl],
   [comesNotBefore 5 4 Refl, comesNotBefore 5 5 Refl, comesBefore 5 11 Refl, comesBefore 5 12 Refl],
   [comesNotBefore 11 4 Refl, comesNotBefore 11 5 Refl, comesNotBefore 11 11 Refl, comesBefore 11 12 Refl],
   [comesNotBefore 12 4 Refl, comesNotBefore 12 5 Refl, comesNotBefore 12 11 Refl, comesNotBefore 12 12 Refl]]
controlOrderMatrix True =
  [[comesNotBefore 7 7 Refl, comesBefore 7 8 Refl, comesBefore 7 11 Refl, comesBefore 7 12 Refl],
   [comesNotBefore 8 7 Refl, comesNotBefore 8 8 Refl, comesBefore 8 11 Refl, comesBefore 8 12 Refl],
   [comesNotBefore 11 7 Refl, comesNotBefore 11 8 Refl, comesNotBefore 11 11 Refl, comesBefore 11 12 Refl],
   [comesNotBefore 12 7 Refl, comesNotBefore 12 8 Refl, comesNotBefore 12 11 Refl, comesNotBefore 12 12 Refl]]

private
0 orderOfSwappedRows : (packed : Bool) -> {a, b : ControlRow} ->
  Elem a (transientRows packed) -> Elem b (transientRows packed) -> OrderedPairTransport a b
orderOfSwappedRows packed x y = indexAll y (indexAll x (controlOrderMatrix packed))

private
0 kindUnchanged : (row : ControlRow) -> fst (snd (swapControlRow row)) = fst (snd row)
kindUnchanged (_, _, _) = Refl

private
0 stampChanged : (row : ControlRow) -> snd (snd (swapControlRow row)) = swapTransientStamp (snd (snd row))
stampChanged (_, _, _) = Refl

private
0 ordinalChanged : (row : ControlRow) -> fst (swapControlRow row) = swapControlOrdinal (fst row)
ordinalChanged (_, _, _) = Refl

private
0 CheckedTransientRoster : Bool -> Type
CheckedTransientRoster packed = LocatedGeneratedOrchestration Nat Bool Unit Unit (const Unit) transientNames
  (certifiedTrace (transientTape packed))

private
0 observedRow : {packed : Bool} -> (event : CheckedTransientRoster packed) -> Elem (l3r13PacketRow event) (transientRows packed)
observedRow {packed} event = replace {p = Elem (l3r13PacketRow event)} (transientRoster packed)
  (l3r13ReadControlPacket transientNames (certifiedTrace (transientTape packed)) event)

private
0 packedPartner : (packed : Bool) -> (source : CheckedTransientRoster packed) ->
  (target : CheckedTransientRoster (not packed) ** l3r13PacketRow target = swapControlRow (l3r13PacketRow source))
packedPartner packed source = l3r13ReifyControlPacket transientNames (certifiedTrace (transientTape (not packed)))
  (replace {p = Elem (swapControlRow (l3r13PacketRow source))} (sym (transientRoster (not packed)))
    (swapRows packed (observedRow {packed} source)))

private
0 partneredKind : (packed : Bool) -> (source : CheckedTransientRoster packed) ->
  generatedRemoval (DPair.fst (packedPartner packed source)) = generatedRemoval source
partneredKind packed source = trans (cong (fst . snd) (DPair.snd (packedPartner packed source)))
  (kindUnchanged (l3r13PacketRow source))

private
0 partneredStamp : (packed : Bool) -> (source : CheckedTransientRoster packed) ->
  swapTransientStamp (generatedCurrent source) = generatedCurrent (DPair.fst (packedPartner packed source))
partneredStamp packed source = sym (trans (cong (snd . snd) (DPair.snd (packedPartner packed source)))
  (stampChanged (l3r13PacketRow source)))

private
0 partneredOrdinal : (packed : Bool) -> (source : CheckedTransientRoster packed) ->
  locatedActionOrdinal (generatedOccurrence (DPair.fst (packedPartner packed source))) =
    swapControlOrdinal (locatedActionOrdinal (generatedOccurrence source))
partneredOrdinal packed source = trans (cong fst (DPair.snd (packedPartner packed source)))
  (ordinalChanged (l3r13PacketRow source))

private
0 partneredOrder : (packed : Bool) -> (left, right : CheckedTransientRoster packed) ->
  LT (locatedActionOrdinal (generatedOccurrence left)) (locatedActionOrdinal (generatedOccurrence right)) ->
  LT (locatedActionOrdinal (generatedOccurrence (DPair.fst (packedPartner packed left))))
    (locatedActionOrdinal (generatedOccurrence (DPair.fst (packedPartner packed right))))
partneredOrder packed left right ordered = rewrite partneredOrdinal packed left in rewrite partneredOrdinal packed right in
  orderOfSwappedRows packed (observedRow {packed} left) (observedRow {packed} right) ordered

||| All four generated retire/remove occurrences are matched in order at
||| their actual current generation scans, not just as raw commands.
export
0 transientGeneratedControls : GeneratedOrchestrationMatched Nat Bool Unit Unit (const Unit) transientNames
  (certifiedTrace (transientTape False)) (certifiedTrace (transientTape True)) transientBirthBijection
transientGeneratedControls = MkGeneratedOrchestrationMatched
  (\p => DPair.fst (packedPartner False p)) (\p => DPair.fst (packedPartner True p))
  (partneredKind False) (partneredStamp False) (partneredKind True) (partneredStamp True)
  (\source => trans (partneredOrdinal True (DPair.fst (packedPartner False source)))
    (trans (cong swapControlOrdinal (partneredOrdinal False source))
      (involutiveControlOrdinal (locatedActionOrdinal (generatedOccurrence source)))))
  (\source => trans (partneredOrdinal False (DPair.fst (packedPartner True source)))
    (trans (cong swapControlOrdinal (partneredOrdinal True source))
      (involutiveControlOrdinal (locatedActionOrdinal (generatedOccurrence source)))))
  (partneredOrder False) (partneredOrder True)
