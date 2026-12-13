module DGamma.R242SegmentLicenses

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R222SerialCheckedReplay
import DGamma.R237SegmentedGeometry
import DGamma.R242Segments
import DGamma.R242RequestCell
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Split the aligned tape. The two local words come from its three checked
||| cells. Geometry stores the suffix request equation; the actual producer
||| derives it from the two seals, recovering the original request word.
public export
0 r242SegmentLicenses :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, cut, oldTailStart, originalEnd, reachedEnd : SystemState name key value world error} ->
  {front : Transitions initial cut} -> {originalTail : Transitions oldTailStart originalEnd} ->
  {actor, root : name} -> {component : Component key value world error} ->
  {reached : Transitions initial reachedEnd} ->
  (segments : R242ThreeSegments name key world error value nameEq keyEq front originalTail actor root component reached) ->
  (AlignedTransitions name key world error value nameEq keyEq
     (MoreTransitions (segmentOpening segments) (MoreTransitions (segmentFinishing segments) NoTransitions)),
   AlignedTransitions name key world error value nameEq keyEq (MoreTransitions (segmentRoot segments) NoTransitions),
   AlignedTransitions name key world error value nameEq keyEq (segmentSuffix segments),
   macroNativeWord (MoreTransitions (segmentOpening segments) (MoreTransitions (segmentFinishing segments) NoTransitions)) = [LBegin actor, LAdvance actor],
   macroNativeWord (MoreTransitions (segmentRoot segments) NoTransitions) = [OInsert root Root component],
   macroNativeWord (MoreTransitions (segmentOpening segments) (MoreTransitions (segmentFinishing segments)
     (MoreTransitions (segmentRoot segments) (segmentSuffix segments)))) =
       [LBegin actor, LAdvance actor] ++ [OInsert root Root component] ++ macroNativeWord originalTail)
r242SegmentLicenses {name} {key} {world} {error} {value} {nameEq} {keyEq}
    {cut} {reachedEnd} {originalTail} {actor} {root} {component} segments =
  (Builtin.fst splitLife, Builtin.fst splitRoot, Builtin.snd splitRoot, lifeWord, rootWord,
    trans (r237NativeWordAppend life (appendTransitions singletonRoot (segmentSuffix segments)))
      (cong2 (++) lifeWord (trans (r237NativeWordAppend singletonRoot (segmentSuffix segments))
        (cong2 (++) rootWord (segmentSuffixRequests segments)))))
  where
    0 life : Transitions cut (segmentLifeEnd segments)
    life = MoreTransitions (segmentOpening segments) (MoreTransitions (segmentFinishing segments) NoTransitions)

    0 singletonRoot : Transitions (segmentLifeEnd segments) (segmentRootEnd segments)
    singletonRoot = MoreTransitions (segmentRoot segments) NoTransitions

    0 splitLife : (AlignedTransitions name key world error value nameEq keyEq life,
      AlignedTransitions name key world error value nameEq keyEq (appendTransitions singletonRoot (segmentSuffix segments)))
    splitLife = alignedAppendSplit life (appendTransitions singletonRoot (segmentSuffix segments)) (segmentAligned segments)

    0 splitRoot : (AlignedTransitions name key world error value nameEq keyEq singletonRoot,
      AlignedTransitions name key world error value nameEq keyEq (segmentSuffix segments))
    splitRoot = alignedAppendSplit singletonRoot (segmentSuffix segments) (Builtin.snd splitLife)

    0 lifeWord : macroNativeWord life = [LBegin actor, LAdvance actor]
    lifeWord = trans (r242NativeConsRequest (segmentOpening segments) (MoreTransitions (segmentFinishing segments) NoTransitions))
      (cong2 (::) (segmentOpeningAction segments)
        (trans (r242NativeConsRequest (segmentFinishing segments) NoTransitions) (cong2 (::) (segmentFinishingAction segments) Refl)))

    0 rootWord : macroNativeWord singletonRoot = [OInsert root Root component]
    rootWord = trans (r242NativeConsRequest (segmentRoot segments) NoTransitions) (cong2 (::) (segmentRootAction segments) Refl)
