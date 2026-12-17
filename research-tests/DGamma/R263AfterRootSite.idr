module DGamma.R263AfterRootSite

import DGamma.Calculus
import DGamma.CP3
import DGamma.R227EmptyRootSyntax
import DGamma.R239PhysicalTail
import DGamma.R262TargetCut
import DGamma.R263EmbedMeasured
import DGamma.R263NativeWordCount
import Data.List

%default total
%unbound_implicits off

||| Lift a particular local target suffix site past the actual checked
||| pending root and the measured activation, in their original order.
public export
0 r263AfterRootSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {position : Nat} -> {word : List (Action name key value world error, RuleTag)} ->
  {root : name} -> {component : Component key value world error} ->
  (cut : R262TargetCut tape position word root component) ->
  {request : Action name key value world error} -> {tag : RuleTag} -> {offset : Nat} ->
  R239MeasuredSite request tag offset (targetAfterRoot cut) ->
  R239MeasuredSite request tag (position + (length word + S offset)) tape
r263AfterRootSite {tape} cut {request} {tag} {offset} site =
  replace {p = \at => R239MeasuredSite request tag at tape}
    (cong2 (+) (targetBeforeCount cut) (cong (+ S offset) (r263NativeWordCount (targetCoreWord cut))))
    (r263EmbedMeasured tape (targetBefore cut)
      (appendTransitions (targetCore cut) (MoreTransitions (targetRootEdge cut) (targetAfterRoot cut))) NoTransitions
      (trans (cong (appendTransitions (targetBefore cut)) (emptyRootRightIdentity _)) (targetCutExact cut))
      (r263EmbedMeasured _ (targetCore cut) (MoreTransitions (targetRootEdge cut) (targetAfterRoot cut)) NoTransitions
        (cong (appendTransitions (targetCore cut)) (emptyRootRightIdentity _))
        (r263EmbedMeasured _ (MoreTransitions (targetRootEdge cut) NoTransitions) (targetAfterRoot cut) NoTransitions
          (cong (MoreTransitions (targetRootEdge cut)) (emptyRootRightIdentity _)) site)))
