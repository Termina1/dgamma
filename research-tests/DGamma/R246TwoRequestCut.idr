module DGamma.R246TwoRequestCut

import DGamma.Calculus
import DGamma.CP3
import DGamma.R222SerialCheckedReplay
import Data.List

%default total
%unbound_implicits off

||| Drop two observed native requests from a genuine tape and keep both
||| checked edge objects and the actual dependent continuation. Matching
||| the requests never serves as evidence about the native rule tags.
public export
0 r246TwoRequestCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} ->
  (tape : Transitions initial final) ->
  (a, b : Action name key value world error) -> (word : List (Action name key value world error)) ->
  macroNativeWord tape = a :: b :: word ->
  (next : SystemState name key value world error ** start : SystemState name key value world error **
   first : Transition initial next ** second : Transition next start ** continuation : Transitions start final **
   (MoreTransitions first (MoreTransitions second continuation) = tape,
    transitionAction first = a, transitionAction second = b, macroNativeWord continuation = word))
r246TwoRequestCut NoTransitions a b word observed = case observed of Refl impossible
r246TwoRequestCut (MoreTransitions (Fired _ _ _ _ _) NoTransitions) a b word observed =
  case observed of Refl impossible
r246TwoRequestCut (MoreTransitions {middle = next} (Fired n0 k0 request0 tag0 checked0)
    (MoreTransitions {middle = start} (Fired n1 k1 request1 tag1 checked1) rest)) a b word observed =
  case consInjective observed of
    (firstRequest, remainder) => case consInjective remainder of
      (secondRequest, actualWord) => (next ** start ** Fired n0 k0 request0 tag0 checked0 ** Fired n1 k1 request1 tag1 checked1 **
        rest ** (Refl, firstRequest, secondRequest, actualWord))
