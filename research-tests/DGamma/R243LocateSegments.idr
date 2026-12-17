module DGamma.R243LocateSegments

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R242Segments
import DGamma.R243SuffixLifecycle
import DGamma.R243FinishBody
import DGamma.R243NeighborSite
import Decidable.Equality

%default total
%unbound_implicits off

||| Decode the actual aligned Begin and Finish cells. The retained front
||| is untouched and the suffix is the moved root followed by replay.
public export
0 r243LocateSegments :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor, root : name) ->
  (component : Component key value world error) ->
  {initial, cut, oldTailStart, originalEnd, reachedEnd : SystemState name key value world error} ->
  (front : Transitions initial cut) -> (originalTail : Transitions oldTailStart originalEnd) ->
  {reached : Transitions initial reachedEnd} ->
  (segments : R242ThreeSegments name key world error value nameEq keyEq front originalTail actor root component reached) ->
  NoLifecycleBy actor front -> NoLifecycleBy actor originalTail ->
  supportedActiveAt @{nameEq} actor reachedEnd = True ->
  R243NeighborSite name key world error value nameEq keyEq front originalTail actor root component segments
r243LocateSegments nameEq keyEq actor root component {cut} front originalTail
    (MkR242ThreeSegments opened closed _ _ _ rootEdge suffix assembly
      (AlignedStep _ _ beginChecked _ (AlignedStep _ _ finishChecked _ _))
      Refl Refl Refl Refl rootAction rootTag tailWords) noEarlier noOriginalLater finalActive =
  MkR243NeighborSite
    (MkLocatedOpenEpisodeBlock cut opened closed front (MkBeginStep beginChecked)
      (MoreTransitions (Fired nameEq keyEq (LAdvance actor) LFinishTag finishChecked) NoTransitions)
      (Builtin.fst (r243FinishBody nameEq keyEq actor finishChecked))
      (Builtin.snd (r243FinishBody nameEq keyEq actor finishChecked))
      (MoreTransitions rootEdge suffix) noEarlier
      (NoLifecycleByStep rootEdge suffix
        (\life, _ => case trans (sym (cong isLifecycleAction rootAction)) life of Refl impossible)
        (r243NoLifecycleByWord originalTail suffix tailWords noOriginalLater))
      finalActive assembly)
    Refl
