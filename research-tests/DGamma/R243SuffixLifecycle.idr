module DGamma.R243SuffixLifecycle

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.R222SerialCheckedReplay
import Data.List

%default total
%unbound_implicits off

||| Exclude an actor's lifecycle on a replayed tail using the original
||| tail's true request word, not equality of states, tags, or dictionaries.
public export
0 r243NoLifecycleByWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, originalEnd, afterStart, reachedEnd : SystemState name key value world error} ->
  {actor : name} -> (original : Transitions before originalEnd) ->
  (reached : Transitions afterStart reachedEnd) ->
  macroNativeWord reached = macroNativeWord original ->
  NoLifecycleBy actor original -> NoLifecycleBy actor reached
r243NoLifecycleByWord NoTransitions NoTransitions words NoLifecycleByEnd = NoLifecycleByEnd
r243NoLifecycleByWord NoTransitions (MoreTransitions (Fired _ _ _ _ _) _) words NoLifecycleByEnd =
  case words of Refl impossible
r243NoLifecycleByWord (MoreTransitions (Fired _ _ _ _ _) _) NoTransitions words (NoLifecycleByStep _ _ _ _) =
  case words of Refl impossible
r243NoLifecycleByWord
    (MoreTransitions (Fired srcN srcK oldAction srcTag srcChecked) original)
    (MoreTransitions (Fired dstN dstK newAction dstTag dstChecked) reached)
    words (NoLifecycleByStep _ _ forbid earlier) =
  NoLifecycleByStep (Fired dstN dstK newAction dstTag dstChecked) reached
    (\life, named => forbid
      (trans (sym (cong isLifecycleAction (Builtin.fst (consInjective words)))) life)
      (trans (o19TransitionActorOwner (Fired srcN srcK oldAction srcTag srcChecked))
        (trans (sym (cong actionOwner (Builtin.fst (consInjective words))))
          (trans (sym (o19TransitionActorOwner (Fired dstN dstK newAction dstTag dstChecked))) named))))
    (r243NoLifecycleByWord original reached (Builtin.snd (consInjective words)) earlier)
