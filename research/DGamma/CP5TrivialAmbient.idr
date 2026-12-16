module DGamma.CP5TrivialAmbient

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.Unified

%default total
%unbound_implicits off

||| Forgetting the ambient state (Def. 33, lines 938–950) loses no
||| information about the *change* made by a map that leaves it alone.
||| The law is on any defined application, including off-trace probes.
public export
PreservesAmbient : {name, key, world : Type} -> {value : key -> Type} ->
  PartialEffectMap name key value world -> Type
PreservesAmbient effect = (origin, output : EffectState name key value world) ->
  effect origin = Just output -> effectAmbient output = effectAmbient origin

||| No generator of the native tape writes ambient: this quantifies over
||| actual rule maps, reachable forwards and inverses at every yield origin.
||| It is weaker than requiring the type of the ambient state to be Unit.
public export
TraceNoAmbientWrites : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  Transitions first last -> Type
TraceNoAmbientWrites {name} {key} {world} {error} {value} trace =
  (actor : name) ->
  (generator : TraceEffectGenerator name key world error value actor trace) ->
  PreservesAmbient (traceGeneratorMap generator)

||| Ambient silence is closed under the monoid multiplication of (54).
export
0 composePreservesAmbient : {name, key, world : Type} -> {value : key -> Type} ->
  (after, before : PartialEffectMap name key value world) ->
  PreservesAmbient after -> PreservesAmbient before ->
  PreservesAmbient (partialCompose after before)
composePreservesAmbient after before afterSilent beforeSilent origin output runs =
  observe (before origin) Refl
  where
    0 composeAt : (middle : Maybe (EffectState name key value world)) ->
      before origin = middle -> partialCompose after before origin = (middle >>= after)
    composeAt Nothing exact = rewrite exact in Refl
    composeAt (Just middle) exact = rewrite exact in Refl

    0 observe : (middle : Maybe (EffectState name key value world)) ->
      before origin = middle -> effectAmbient output = effectAmbient origin
    observe Nothing exact = absurd (trans (sym (composeAt Nothing exact)) runs)
    observe (Just middle) exact = trans
      (afterSilent middle output (trans (sym (composeAt (Just middle) exact)) runs))
      (beforeSilent origin middle exact)

||| Every product of no-write generators leaves ambient unchanged.
export
0 transformationPreservesAmbient :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  {trace : Transitions first last} -> {actor : name} ->
  TraceNoAmbientWrites trace ->
  (word : TraceEffectTransformation name key world error value actor trace) ->
  PreservesAmbient (runTraceEffectTransformation word)
transformationPreservesAmbient silent TraceIdentity origin origin Refl = Refl
transformationPreservesAmbient {actor} silent (TraceGenerator generator) origin output runs =
  silent actor generator origin output runs
transformationPreservesAmbient silent (TraceCompose after before) origin output runs =
  composePreservesAmbient (runTraceEffectTransformation after) (runTraceEffectTransformation before)
    (transformationPreservesAmbient silent after) (transformationPreservesAmbient silent before)
    origin output runs

||| A unit ambient is a special case, not a change to the calculus.
export
0 unitTraceNoAmbientWrites : {name, key, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value Unit error} ->
  {trace : Transitions first last} -> TraceNoAmbientWrites trace
unitTraceNoAmbientWrites _ _ (MkEffectState () _) (MkEffectState () _) _ = Refl
