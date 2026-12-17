module DGamma.L2R33RegistrationPrefix

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R23ChainWord
import DGamma.L2R32LocatedWord
import Data.List
import Data.List.Quantifiers
import Data.Maybe

import Data.DPair

import DGamma.Metatheory

import Data.List.Elem

%default total
%unbound_implicits off

||| Root insertion is intentionally allowed; this forbids only child births.
public export
nonChildInsert : {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> Bool
nonChildInsert (OInsert _ (ChildOf _) _) = False
nonChildInsert _ = True

||| A located registration contributes its exact component-bearing action at
||| its physical ordinal. A suffix word satisfying the classifier has none.
export
0 noChildOccurrence : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {run : Transitions first final} ->
  {child, parent : name} -> {component : Component key value world error} ->
  (0 clean : All (\action => nonChildInsert action = True) (chainWord run)) ->
  LocatedGeneratedRegistration child parent component run -> Void
noChildOccurrence {name} {key} {world} {error} {value} {child} {parent} {component} {run} clean occ =
  absurd (checkedSlot (registrationOrdinal occ) (chainWord run) clean
    (locatedWordSlot (MkLocatedActionOccurrence (registrationBefore occ) (registrationAfter occ)
      (beforeRegistration occ) (registrationTransition occ) (afterRegistration occ)
      (registrationAction occ) (registrationDecomposition occ))))
  where
    0 checkedSlot : (slot : Nat) -> (word : List (Action name key value world error)) ->
      All (\action => nonChildInsert action = True) word ->
      wordSlot slot word = Just (OInsert child (ChildOf parent) component) -> False = True
    checkedSlot slot [] [] equation = case equation of Refl impossible
    checkedSlot 0 (item :: rest) (yes :: later) equation = case equation of Refl => yes
    checkedSlot (S slot) (item :: rest) (yes :: later) equation = checkedSlot slot rest later equation

||| Inclusion through an actual native head, retaining the located edge.
export
prependRegistration : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, middle, final : SystemState name key value world error} ->
  {0 child, parent : name} -> {0 component : Component key value world error} ->
  {0 run : Transitions middle final} -> (edge : Transition first middle) ->
  LocatedGeneratedRegistration child parent component run ->
  LocatedGeneratedRegistration child parent component (MoreTransitions edge run)
prependRegistration edge (MkLocatedGeneratedRegistration before after earlier birth later label split) =
  MkLocatedGeneratedRegistration before after (MoreTransitions edge earlier) birth later label
    (cong (MoreTransitions edge) split)

||| An executable copy, with an erased certificate of the conserved ordinal.
||| The target keeps the entire source label, including its component index.
public export
record PrefixRegistrationCopy {name, key, world, error : Type} {value : key -> Type}
  {0 first, fromEnd, toEnd : SystemState name key value world error}
  {0 child, parent : name} {0 component : Component key value world error}
  {0 source : Transitions first fromEnd} (0 target : Transitions first toEnd)
  (0 occurrence : LocatedGeneratedRegistration child parent component source) where
  constructor MkPrefixRegistrationCopy
  copiedRegistration : LocatedGeneratedRegistration child parent component target
  0 copiedOrdinal : registrationOrdinal copiedRegistration = registrationOrdinal occurrence

||| Only a type-level view: intermediate states in Transitions are erased.
||| Runtime reconstruction below instead retains the states from the input
||| LocatedGeneratedRegistration and the actual supplied target tail.
0 nativeFront : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, final : SystemState name key value world error} -> Transitions first final ->
  Maybe (mid : SystemState name key value world error **
    (Transition first mid, Transitions mid final))
nativeFront NoTransitions = Nothing
nativeFront (MoreTransitions {middle} step rest) = Just (middle ** (step, rest))

||| One typed projection law on native front views. Head and tail consumers
||| choose their own dependent package; neither compares proof fields.
0 projectEqualFront : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, leftMid, rightMid, final : SystemState name key value world error} ->
  {0 left : Transition first leftMid} -> {0 lrest : Transitions leftMid final} ->
  {0 right : Transition first rightMid} -> {0 rrest : Transitions rightMid final} ->
  {0 a : Type} ->
  (0 project : (mid : SystemState name key value world error ** (Transition first mid, Transitions mid final)) -> a) ->
  (0 actual : MoreTransitions left lrest = MoreTransitions right rrest) ->
  project (leftMid ** (left, lrest)) = project (rightMid ** (right, rrest))
projectEqualFront project actual = cong project (justInjective (cong nativeFront actual))

||| Reuse the occurrence's relevant states and edge; the target's remainder
||| is relevant, while the equality of the two exact native heads is erased.
0 headIndex : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, final : SystemState name key value world error} ->
  (mid : SystemState name key value world error ** (Transition first mid, Transitions mid final)) ->
  (mid : SystemState name key value world error ** Transition first mid)
headIndex (mid ** (step, _)) = (mid ** step)

0 tailIndex : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, final : SystemState name key value world error} ->
  (mid : SystemState name key value world error ** (Transition first mid, Transitions mid final)) ->
  (mid : SystemState name key value world error ** Transitions mid final)
tailIndex (mid ** (_, rest)) = (mid ** rest)

headAtTarget : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 middle, final : SystemState name key value world error} ->
  {0 child, parent : name} -> {0 component : Component key value world error} ->
  (before, after : SystemState name key value world error) ->
  (birth : Transition before after) -> {0 head : Transition before middle} ->
  (tail : Transitions middle final) ->
  (0 sameHead : (the (mid : SystemState name key value world error ** Transition before mid) (after ** birth)) = (middle ** head)) ->
  (0 label : transitionAction birth = OInsert child (ChildOf parent) component) ->
  (occ : LocatedGeneratedRegistration child parent component (MoreTransitions head tail) ** registrationOrdinal occ = 0)
headAtTarget {name} {key} {world} {error} {value} {final} {child} {parent} {component}
  before after birth tail sameHead label =
  (replace {p = result} sameHead (\remaining =>
    (MkLocatedGeneratedRegistration before after NoTransitions birth remaining label Refl ** Refl))) tail
  where
    0 result : (mid : SystemState name key value world error ** Transition before mid) -> Type
    result (mid ** step) = (remaining : Transitions mid final) ->
      (occ : LocatedGeneratedRegistration child parent component (MoreTransitions step remaining) ** registrationOrdinal occ = 0)

||| Reindex only along the equality of the exact native residual trace.
||| The runtime prefix, action, occurrence endpoints and tail are preserved.
occurrenceAtResidual : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 from, to, end : SystemState name key value world error} ->
  {0 child, parent : name} -> {0 component : Component key value world error} ->
  {0 source : Transitions from end} -> {0 residual : Transitions to end} ->
  (old : LocatedGeneratedRegistration child parent component source) ->
  (0 sameTrace : (the (mid : SystemState name key value world error ** Transitions mid end) (from ** source)) = (to ** residual)) ->
  (occ : LocatedGeneratedRegistration child parent component residual ** registrationOrdinal occ = registrationOrdinal old)
occurrenceAtResidual {name} {key} {world} {error} {value} {end} {child} {parent} {component} old sameTrace =
  replace {p = result} sameTrace (old ** Refl)
  where
    0 result : (mid : SystemState name key value world error ** Transitions mid end) -> Type
    result (_ ** trace) = (occ : LocatedGeneratedRegistration child parent component trace ** registrationOrdinal occ = registrationOrdinal old)

||| Copy a generation by native physical position, not by inspecting its
||| name, component or dictionary. The target tail may contain root births.
export
copySharedRegistration : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, cut, fromEnd, toEnd : SystemState name key value world error} ->
  (shared : Transitions first cut) -> (sourceTail : Transitions cut fromEnd) ->
  (targetTail : Transitions cut toEnd) ->
  (0 clean : All (\action => nonChildInsert action = True) (chainWord sourceTail)) ->
  {0 child, parent : name} -> {0 component : Component key value world error} ->
  (occ : LocatedGeneratedRegistration child parent component (appendTransitions shared sourceTail)) ->
  PrefixRegistrationCopy (appendTransitions shared targetTail) occ
copySharedRegistration NoTransitions sourceTail targetTail clean occ = void (noChildOccurrence clean occ)
copySharedRegistration (MoreTransitions head rest) sourceTail targetTail clean
  (MkLocatedGeneratedRegistration before after NoTransitions birth later label split) =
    case headAtTarget before after birth (appendTransitions rest targetTail) (projectEqualFront headIndex split) label of
      (copy ** same) => MkPrefixRegistrationCopy copy same
copySharedRegistration {name} {key} {world} {error} {value} (MoreTransitions head rest) sourceTail targetTail clean
  (MkLocatedGeneratedRegistration before after (MoreTransitions leading earlier) birth later label split) =
    case occurrenceAtResidual (MkLocatedGeneratedRegistration before after earlier birth later label Refl)
      (projectEqualFront tailIndex split) of
      (here ** inputOrdinal) => case copySharedRegistration rest sourceTail targetTail clean here of
        MkPrefixRegistrationCopy copy same => MkPrefixRegistrationCopy (prependRegistration head copy)
          (trans (prependCount head copy) (cong S (trans same inputOrdinal)))
  where
    0 prependCount : {0 a, b, c : SystemState name key value world error} ->
      {0 child, parent : name} -> {0 component : Component key value world error} ->
      {0 run : Transitions b c} -> (edge : Transition a b) ->
      (occ : LocatedGeneratedRegistration child parent component run) ->
      registrationOrdinal (prependRegistration edge occ) = S (registrationOrdinal occ)
    prependCount edge (MkLocatedGeneratedRegistration _ _ _ _ _ _ _) = Refl

||| Frozen CP3 tree correspondence for arbitrary exact shared prefixes and
||| child-birth-free changed suffixes. Its two maps are relevant functions.
||| Every original generation is accounted for by a same-ordinal twin.
export
sharedRegistrationCorrespondence : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, cut, originalEnd, canonicalEnd : SystemState name key value world error} ->
  (shared : Transitions first cut) -> (originalTail : Transitions cut originalEnd) ->
  (canonicalTail : Transitions cut canonicalEnd) ->
  (0 originalClean : All (\action => nonChildInsert action = True) (chainWord originalTail)) ->
  (0 canonicalClean : All (\action => nonChildInsert action = True) (chainWord canonicalTail)) ->
  CanonicalRegistrationCorrespondence (appendTransitions shared originalTail) (appendTransitions shared canonicalTail) []
sharedRegistrationCorrespondence {name} {key} {world} {error} {value}
  shared originalTail canonicalTail originalClean canonicalClean =
  MkCanonicalRegistrationCorrespondence intoOriginal accounted injective (\_, absent => absurd absent)
  where
    intoOriginal : {child, parent : name} -> {component : Component key value world error} ->
      LocatedGeneratedRegistration child parent component (appendTransitions shared canonicalTail) ->
      LocatedGeneratedRegistration child parent component (appendTransitions shared originalTail)
    intoOriginal occ = copiedRegistration (copySharedRegistration shared canonicalTail originalTail canonicalClean occ)
    0 intoGeneration : {child, parent : name} -> {component : Component key value world error} ->
      (occ : LocatedGeneratedRegistration child parent component (appendTransitions shared canonicalTail)) ->
      registrationGeneration (intoOriginal occ) = registrationGeneration occ
    intoGeneration {child} occ = cong (MkRegistrationGeneration child)
      (copiedOrdinal (copySharedRegistration shared canonicalTail originalTail canonicalClean occ))
    accounted : {child, parent : name} -> {component : Component key value world error} ->
      (occ : LocatedGeneratedRegistration child parent component (appendTransitions shared originalTail)) ->
      Either (Elem (registrationGeneration occ) [])
        (copy : LocatedGeneratedRegistration child parent component (appendTransitions shared canonicalTail) **
         registrationGeneration (intoOriginal copy) = registrationGeneration occ)
    accounted {child} occ = case copySharedRegistration shared originalTail canonicalTail originalClean occ of
      MkPrefixRegistrationCopy copy same => Right (copy **
        trans (intoGeneration copy) (cong (MkRegistrationGeneration child) same))
    0 injective : {child, parent : name} -> {component : Component key value world error} ->
      (left, right : LocatedGeneratedRegistration child parent component (appendTransitions shared canonicalTail)) ->
      registrationGeneration (intoOriginal left) = registrationGeneration (intoOriginal right) ->
      registrationGeneration left = registrationGeneration right
    injective left right exact = trans (sym (intoGeneration left)) (trans exact (intoGeneration right))

||| Child-free suffixes compose using the word of actual native appends.
export
0 appendChildFree : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, cut, end : SystemState name key value world error} ->
  (front : Transitions first cut) -> (tail : Transitions cut end) ->
  (0 before : All (\a => nonChildInsert a = True) (chainWord front)) ->
  (0 after : All (\a => nonChildInsert a = True) (chainWord tail)) ->
  All (\a => nonChildInsert a = True) (chainWord (appendTransitions front tail))
appendChildFree {name} {key} {world} {error} {value} front tail before after =
  replace {p = All (\a => nonChildInsert a = True)} (sym (chainWordAppend front tail)) (combine before after)
  where
    0 combine : {0 left, right : List (Action name key value world error)} ->
      All (\a => nonChildInsert a = True) left -> All (\a => nonChildInsert a = True) right ->
      All (\a => nonChildInsert a = True) (left ++ right)
    combine [] rest = rest
    combine (yes :: earlier) rest = yes :: combine earlier rest
