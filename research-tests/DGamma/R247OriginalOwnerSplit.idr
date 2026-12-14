module DGamma.R247OriginalOwnerSplit

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R239SourceTail
import DGamma.R240OriginalRootBegin
import Decidable.Equality

%default total
%unbound_implicits off

||| For the separate R239 case whose authentic owner Begin ends the
||| earlier frame, isolate the complete original post-opening core plus
||| its singleton root. The foreign neighbor and its tail are exterior.
public export
0 r247OriginalOwnerSplit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, actor, root : name} ->
  {component : Component key value world error} ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {pre, end : SystemState name key value world error} ->
  (earlier : Transitions (sourceFirst input) pre) -> (opening : BeginStep nameEq keyEq owner pre (sourceCoreFirst input)) ->
  appendTransitions earlier (MoreTransitions (beginTransition opening) NoTransitions) = sourceEarlier input ->
  (tail : Transitions (sourceFinished input) end) ->
  appendTransitions (r239Front input) (MoreTransitions (r240SourceRoot input)
    (MoreTransitions (beginTransition (sourceOpening input)) (r240SourceSuffix input tail))) = r240OriginalWithTail input tail ->
  appendTransitions earlier (MoreTransitions (beginTransition opening)
    (appendTransitions (appendTransitions (MoreTransitions (sourceCoreHead input) (sourceCoreTail input))
      (MoreTransitions (r240SourceRoot input) NoTransitions))
      (MoreTransitions (beginTransition (sourceOpening input)) (r240SourceSuffix input tail)))) = r240OriginalWithTail input tail
r247OriginalOwnerSplit input earlier opening cut tail nativeSplit =
  trans (sym (appendTransitionsAssociative earlier (MoreTransitions (beginTransition opening) NoTransitions)
      (appendTransitions (appendTransitions (MoreTransitions (sourceCoreHead input) (sourceCoreTail input))
         (MoreTransitions (r240SourceRoot input) NoTransitions))
         (MoreTransitions (beginTransition (sourceOpening input)) (r240SourceSuffix input tail)))))
    (trans (cong (\segment => appendTransitions segment
      (appendTransitions (appendTransitions (MoreTransitions (sourceCoreHead input) (sourceCoreTail input))
        (MoreTransitions (r240SourceRoot input) NoTransitions))
        (MoreTransitions (beginTransition (sourceOpening input)) (r240SourceSuffix input tail)))) cut)
      (trans (cong (appendTransitions (sourceEarlier input))
         (appendTransitionsAssociative (MoreTransitions (sourceCoreHead input) (sourceCoreTail input))
          (MoreTransitions (r240SourceRoot input) NoTransitions)
          (MoreTransitions (beginTransition (sourceOpening input)) (r240SourceSuffix input tail))))
        (trans (sym (appendTransitionsAssociative (sourceEarlier input) (MoreTransitions (sourceCoreHead input) (sourceCoreTail input))
          (MoreTransitions (r240SourceRoot input)
            (MoreTransitions (beginTransition (sourceOpening input)) (r240SourceSuffix input tail))))) nativeSplit)))
