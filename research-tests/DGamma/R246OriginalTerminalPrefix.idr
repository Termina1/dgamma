module DGamma.R246OriginalTerminalPrefix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R236NativeTape
import DGamma.R239SourceTail
import DGamma.R240OriginalRootBegin
import Decidable.Equality

%default total
%unbound_implicits off

||| Identify the original native prefix from a genuine terminal split of
||| the R239 core. This commits to the checked source prefix, not merely
||| the list of request labels before that terminal.
public export
0 r246OriginalTerminalPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, actor, root : name} ->
  {component : Component key value world error} ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {end : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) end) ->
  appendTransitions (r239Front input) (MoreTransitions (r240SourceRoot input)
    (MoreTransitions (beginTransition (sourceOpening input)) (r240SourceSuffix input tail))) = r240OriginalWithTail input tail ->
  {at : SystemState name key value world error} ->
  (prior : Transitions (sourceCoreFirst input) at) ->
  (terminal : Transition at (MkSystemState (sourceAmbient input) (sourceRegistry input))) ->
  appendTransitions prior (MoreTransitions terminal NoTransitions) = MoreTransitions (sourceCoreHead input) (sourceCoreTail input) ->
  r236TakeNative (transitionCount (appendTransitions (sourceEarlier input) prior)) (r240OriginalWithTail input tail) =
  (at ** appendTransitions (sourceEarlier input) prior)
r246OriginalTerminalPrefix {name} {key} {world} {error} {value} input {end} tail nativeSplit {at} prior terminal split =
  observe (MoreTransitions (r240SourceRoot input) (MoreTransitions (beginTransition (sourceOpening input)) (r240SourceSuffix input tail))) {same = Refl}
  where
    0 observe :
      (suffix : Transitions (MkSystemState (sourceAmbient input) (sourceRegistry input)) end) ->
      {0 same : suffix = MoreTransitions (r240SourceRoot input) (MoreTransitions (beginTransition (sourceOpening input)) (r240SourceSuffix input tail))} ->
      r236TakeNative (transitionCount (appendTransitions (sourceEarlier input) prior)) (r240OriginalWithTail input tail) =
      (at ** appendTransitions (sourceEarlier input) prior)
    observe suffix {same} =
      trans (cong (r236TakeNative (transitionCount (appendTransitions (sourceEarlier input) prior)))
        (sym (trans (appendTransitionsAssociative (sourceEarlier input) prior (MoreTransitions terminal suffix))
          (trans (cong (appendTransitions (sourceEarlier input)) (sym (appendTransitionsAssociative prior (MoreTransitions terminal NoTransitions) suffix)))
            (trans (sym (appendTransitionsAssociative (sourceEarlier input) (appendTransitions prior (MoreTransitions terminal NoTransitions)) suffix))
              (trans (cong (\core => appendTransitions (appendTransitions (sourceEarlier input) core) suffix) split)
                (trans (cong (appendTransitions (r239Front input)) same) nativeSplit)))))))
        (r236NativeTakenAppend (appendTransitions (sourceEarlier input) prior) (MoreTransitions terminal suffix))
