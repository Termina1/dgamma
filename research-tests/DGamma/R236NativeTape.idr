module DGamma.R236NativeTape

import DGamma.Calculus
import DGamma.CP3
import Data.Nat

%default total
%unbound_implicits off

||| Read at most the requested number of actual native edges, retaining
||| the exact endpoint and edge objects. The count is only a cut selector.
export
0 r236TakeNative : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, z : SystemState name key value world error} -> Nat -> Transitions a z ->
  (b : SystemState name key value world error ** Transitions a b)
r236TakeNative {a} Z native = (a ** NoTransitions)
r236TakeNative (S _) NoTransitions = (_ ** NoTransitions)
r236TakeNative {name} {key} {world} {error} {value} {a} (S more)
  (MoreTransitions {middle} step rest) = prepend (r236TakeNative more rest)
  where
    0 prepend : (b : SystemState name key value world error ** Transitions middle b) ->
      (b : SystemState name key value world error ** Transitions a b)
    prepend (b ** tape) = (b ** MoreTransitions step tape)

||| Drop actual edges rather than reconstruct a suffix from labels.
export
0 r236DropNative : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, z : SystemState name key value world error} -> Nat -> Transitions a z ->
  (b : SystemState name key value world error ** Transitions b z)
r236DropNative {a} Z native = (a ** native)
r236DropNative (S _) NoTransitions = (_ ** NoTransitions)
r236DropNative (S more) (MoreTransitions _ rest) = r236DropNative more rest

||| Count a physically appended tape.
export
0 r236NativeAppendCount : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b, z : SystemState name key value world error} ->
  (frontTape : Transitions a b) -> (tailTape : Transitions b z) ->
  transitionCount (appendTransitions frontTape tailTape) = transitionCount frontTape + transitionCount tailTape
r236NativeAppendCount NoTransitions tailTape = Refl
r236NativeAppendCount (MoreTransitions _ rest) tailTape = cong S (r236NativeAppendCount rest tailTape)

||| Reading the length of a real front tape recovers that exact tape.
export
0 r236NativeTakenAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b, z : SystemState name key value world error} ->
  (frontTape : Transitions a b) -> (tailTape : Transitions b z) ->
  r236TakeNative (transitionCount frontTape) (appendTransitions frontTape tailTape) = (b ** frontTape)
r236NativeTakenAppend NoTransitions tailTape = Refl
r236NativeTakenAppend (MoreTransitions step rest) tailTape =
  rewrite r236NativeTakenAppend rest tailTape in Refl

||| Dropping the length of a real front tape recovers the exact indexed tail.
export
0 r236NativeDroppedAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b, z : SystemState name key value world error} ->
  (frontTape : Transitions a b) -> (tailTape : Transitions b z) ->
  r236DropNative (transitionCount frontTape) (appendTransitions frontTape tailTape) = (b ** tailTape)
r236NativeDroppedAppend NoTransitions tailTape = Refl
r236NativeDroppedAppend (MoreTransitions _ rest) tailTape = r236NativeDroppedAppend rest tailTape

||| Both endpoints and the intervening native tape, from ONE input trace.
export
0 r236ReadNativeSlice : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, z : SystemState name key value world error} ->
  Nat -> Nat -> Transitions a z ->
  (b : SystemState name key value world error ** c : SystemState name key value world error ** Transitions b c)
r236ReadNativeSlice offset width native =
  case r236DropNative offset native of
    (b ** tailTape) => (b ** r236TakeNative width tailTape)

||| Read back the exact dependent middle of a literal double append.
export
0 r236NativeSliceAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b, c, z : SystemState name key value world error} ->
  (frontTape : Transitions a b) -> (middleTape : Transitions b c) -> (tailTape : Transitions c z) ->
  r236ReadNativeSlice (transitionCount frontTape) (transitionCount middleTape)
    (appendTransitions frontTape (appendTransitions middleTape tailTape)) = (b ** c ** middleTape)
r236NativeSliceAppend frontTape middleTape tailTape =
  rewrite r236NativeDroppedAppend frontTape (appendTransitions middleTape tailTape) in
    cong (\packed => (_ ** packed)) (r236NativeTakenAppend middleTape tailTape)
