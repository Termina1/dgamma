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

||| Read two actual decompositions at the same two cuts of one run.
||| No equality between tapes on independently chosen runs is inferred.
export
0 r236SameNativeSlice : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b, c, d, e, z : SystemState name key value world error} ->
  (native : Transitions a z) ->
  (p : Transitions a b) -> (x : Transitions b c) -> (q : Transitions c z) ->
  appendTransitions p (appendTransitions x q) = native ->
  (r : Transitions a d) -> (y : Transitions d e) -> (s : Transitions e z) ->
  appendTransitions r (appendTransitions y s) = native ->
  transitionCount p = transitionCount r -> transitionCount x = transitionCount y ->
  the (start : SystemState name key value world error ** finish : SystemState name key value world error ** Transitions start finish)
    (b ** c ** x) = (d ** e ** y)
r236SameNativeSlice native p x q splitX r y s splitY offset width =
  trans (sym (r236NativeSliceAppend p x q))
    (trans (cong (r236ReadNativeSlice (transitionCount p) (transitionCount x)) splitX)
      (trans (cong (\count => r236ReadNativeSlice count (transitionCount x) native) offset)
        (trans (cong (\count => r236ReadNativeSlice (transitionCount r) count native) width)
          (trans (cong (r236ReadNativeSlice (transitionCount r) (transitionCount y)) (sym splitY))
            (r236NativeSliceAppend r y s)))))

||| Read an equal cut from two literal front/tail splits of the same run.
export
0 r236SameNativePrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b, c, z : SystemState name key value world error} ->
  (native : Transitions a z) ->
  (p : Transitions a b) -> (q : Transitions b z) -> appendTransitions p q = native ->
  (r : Transitions a c) -> (s : Transitions c z) -> appendTransitions r s = native ->
  transitionCount p = transitionCount r ->
  the (cut : SystemState name key value world error ** Transitions a cut) (b ** p) = (c ** r)
r236SameNativePrefix native p q first r s second cut =
  trans (sym (r236NativeTakenAppend p q))
    (trans (cong (r236TakeNative (transitionCount p)) first)
      (trans (cong (\count => r236TakeNative count native) cut)
        (trans (cong (r236TakeNative (transitionCount r)) (sym second)) (r236NativeTakenAppend r s))))

||| If body and tail widths agree in two exact decompositions of this run,
||| cancellation gives the length of their respective front cuts.
export
0 r236FrontCountFromEndAndBody : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b, c, d, e, z : SystemState name key value world error} ->
  (native : Transitions a z) ->
  (p : Transitions a b) -> (x : Transitions b c) -> (q : Transitions c z) ->
  appendTransitions p (appendTransitions x q) = native ->
  (r : Transitions a d) -> (y : Transitions d e) -> (s : Transitions e z) ->
  appendTransitions r (appendTransitions y s) = native ->
  transitionCount x = transitionCount y -> transitionCount q = transitionCount s ->
  transitionCount p = transitionCount r
r236FrontCountFromEndAndBody native p x q splitX r y s splitY body tail =
  plusRightCancel (transitionCount p) (transitionCount r) (transitionCount (appendTransitions y s))
    (trans (cong (transitionCount p +) (sym sameTail))
      (trans (sym (r236NativeAppendCount p (appendTransitions x q)))
        (trans (cong transitionCount (trans splitX (sym splitY))) (r236NativeAppendCount r (appendTransitions y s)))))
  where
    0 sameTail : transitionCount (appendTransitions x q) = transitionCount (appendTransitions y s)
    sameTail = trans (r236NativeAppendCount x q)
      (trans (cong (\count => count + transitionCount q) body)
        (trans (cong (transitionCount y +) tail) (sym (r236NativeAppendCount y s))))
