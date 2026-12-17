module DGamma.L2R27BundleControlScope

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R19IndexedCore
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| An actual earlier root birth within THIS native spine, not a rank or a
||| match by raw name in another block. This observation alone does not
||| identify the current generation when name reuse is permitted.
public export
record EarlierPhysicalBundleBirth {name, key, world, error : Type} {value : key -> Type}
  {first, last : SystemState name key value world error} (trace : Transitions first last)
  (root : name) (controlAt : Nat) where
  constructor MkEarlierPhysicalBundleBirth
  birthAt : Nat
  birthComponent : Component key value world error
  0 birthPrecedes : LT birthAt controlAt
  0 birthObserved : nativeActionAt birthAt trace = Just (OInsert root Root birthComponent)

||| Invert the production-controlled grammar without substituting a name
||| from global history: a root control owes either local incoming history
||| or a *physically earlier* birth in the actual bundle segment.
export
0 orderedControlUsesLocalHistory : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {actor : name} -> {first, cut, start, end : SystemState name key value world error} ->
  {core : Transitions first cut} -> {history : List name} -> {bundle : Transitions start end} ->
  (order : DGamma.CP3.OrderedForcedRootBundle ne actor core history bundle) ->
  (root : name) -> (slot : Nat) ->
  (0 actual : Either (nativeActionAt slot bundle = Just (ORetire root)) (nativeActionAt slot bundle = Just (ORemove root))) ->
  Either (Elem root history) (EarlierPhysicalBundleBirth bundle root slot)
orderedControlUsesLocalHistory {name} {key} {world} {error} {value} order root slot actual = derive order slot actual
  where
    0 headObserved : {source, middle, goal : SystemState name key value world error} ->
      (step : Transition source middle) -> {rest : Transitions middle goal} ->
      (label : Action name key value world error) -> (0 exact : transitionAction step = label) ->
      nativeActionAt 0 (MoreTransitions step rest) = Just label
    headObserved (Fired writer ke a tag checked) label exact = cong Just exact
    0 prepend : {source, middle, goal : SystemState name key value world error} ->
      {step : Transition source middle} -> {rest : Transitions middle goal} -> {n : Nat} ->
      EarlierPhysicalBundleBirth rest root n -> EarlierPhysicalBundleBirth (MoreTransitions step rest) root (S n)
    prepend (MkEarlierPhysicalBundleBirth earlier comp bound read) =
      MkEarlierPhysicalBundleBirth (S earlier) comp (LTESucc bound) read
    0 derive : {source, goal : SystemState name key value world error} ->
      {run : Transitions source goal} -> {prior : List name} ->
      (ordered : DGamma.CP3.OrderedForcedRootBundle ne actor core prior run) -> (n : Nat) ->
      (0 at : Either (nativeActionAt n run = Just (ORetire root)) (nativeActionAt n run = Just (ORemove root))) ->
      Either (Elem root prior) (EarlierPhysicalBundleBirth run root n)
    derive DGamma.CP3.ForcedBundleEnd n (Left absent) = absurd absent
    derive DGamma.CP3.ForcedBundleEnd n (Right absent) = absurd absent
    derive (DGamma.CP3.ForcedBundleInsert new comp step rest label forced following) Z (Left retire) =
      case trans (sym (headObserved step {rest} (OInsert new Root comp) label)) retire of Refl impossible
    derive (DGamma.CP3.ForcedBundleInsert new comp step rest label forced following) Z (Right remove) =
      case trans (sym (headObserved step {rest} (OInsert new Root comp) label)) remove of Refl impossible
    derive (DGamma.CP3.ForcedBundleInsert new comp step rest label forced following) (S n) at =
      case derive following n at of
        Right born => Right (prepend born)
        Left Here => Right (MkEarlierPhysicalBundleBirth 0 comp (LTESucc LTEZero)
          (headObserved step {rest} (OInsert new Root comp) label))
        Left (There earlier) => Left earlier
    derive {prior} (DGamma.CP3.ForcedBundleRetire other fiber step rest present found parent label following) Z (Left retire) =
      Left (replace {p = \selected => Elem selected prior}
        (cong (maybe other actionOwner) (trans (sym (headObserved step {rest} (ORetire other) label)) retire)) present)
    derive (DGamma.CP3.ForcedBundleRetire other fiber step rest present found parent label following) Z (Right remove) =
      case trans (sym (headObserved step {rest} (ORetire other) label)) remove of Refl impossible
    derive (DGamma.CP3.ForcedBundleRetire other fiber step rest present found parent label following) (S n) at =
      case derive following n at of
        Left earlier => Left earlier
        Right born => Right (prepend born)
    derive (DGamma.CP3.ForcedBundleRemove other fiber step rest present found parent label following) Z (Left retire) =
      case trans (sym (headObserved step {rest} (ORemove other) label)) retire of Refl impossible
    derive {prior} (DGamma.CP3.ForcedBundleRemove other fiber step rest present found parent label following) Z (Right remove) =
      Left (replace {p = \selected => Elem selected prior}
        (cong (maybe other actionOwner) (trans (sym (headObserved step {rest} (ORemove other) label)) remove)) present)
    derive (DGamma.CP3.ForcedBundleRemove other fiber step rest present found parent label following) (S n) at =
      case derive following n at of
        Left earlier => Left earlier
        Right born => Right (prepend born)

||| The frozen attached wrapper starts the bundle with `[]`. Every control
||| of a root therefore has an earlier root birth inside that SAME bundle.
||| There is no analogous claim for child controls in the owner core.
export
0 attachedRootControlHasEarlierOwnBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {actor : name} -> {first, cut, start, end : SystemState name key value world error} ->
  {core : Transitions first cut} -> {bundle : Transitions start end} ->
  (order : DGamma.CP3.OrderedForcedRootBundle ne actor core [] bundle) ->
  (root : name) -> (slot : Nat) ->
  (0 actual : Either (nativeActionAt slot bundle = Just (ORetire root)) (nativeActionAt slot bundle = Just (ORemove root))) ->
  EarlierPhysicalBundleBirth bundle root slot
attachedRootControlHasEarlierOwnBirth order root slot actual = case orderedControlUsesLocalHistory order root slot actual of
  Left absent => absurd absent
  Right born => born
