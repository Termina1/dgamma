module DGamma.L2R108ChildOccurrenceAtCut

import Data.DPair
import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R18ReleaseInterval
import DGamma.L2R72PhysicalCut
import DGamma.L2R108OriginalCheckedCells

%default total
%unbound_implicits off

||| The first physical cell is a real insertion occurrence on the very tape
||| of the late birth; its strict ordering is proved from the original split.
export
0 childOccurrenceAtCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {owner, child, root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (0 cells : OriginalCheckedCells owner child (cutSuffix cut)) ->
  (comp : Component key value world error **
    (site : LocatedActionOccurrence (OInsert child (ChildOf owner) comp) tape **
      (locatedActionOrdinal site = ordinal, LT (locatedActionOrdinal site) (locatedActionOrdinal birth))))
childOccurrenceAtCut {owner} {child} {tape} birth {ordinal} cut cells = fromCells cells (cutSplit cut)
  where
    0 strictlyMore : (n, k : Nat) -> LT n (n + S k)
    strictlyMore Z k = LTESucc LTEZero
    strictlyMore (S n) k = LTESucc (strictlyMore n k)

    0 fromHead : (born : SystemState name key value world error) ->
      (edge : Transition (cutState cut) born) -> (rest : Transitions born (actionBeforeState birth)) ->
      (comp : Component key value world error) -> (0 label : transitionAction edge = OInsert child (ChildOf owner) comp) ->
      (0 joined : appendTransitions (cutPrefix cut) (MoreTransitions edge rest) = beforeActionOccurrence birth) ->
      (component : Component key value world error **
        (site : LocatedActionOccurrence (OInsert child (ChildOf owner) component) tape **
          (locatedActionOrdinal site = ordinal, LT (locatedActionOrdinal site) (locatedActionOrdinal birth))))
    fromHead born edge rest comp label joined = (comp ** (MkLocatedActionOccurrence (cutState cut) born (cutPrefix cut) edge
      (appendTransitions rest (MoreTransitions (locatedTransition birth) (afterActionOccurrence birth))) label
      (trans (sym (appendTransitionsAssociative (cutPrefix cut) (MoreTransitions edge rest)
        (MoreTransitions (locatedTransition birth) (afterActionOccurrence birth))))
        (trans (cong (\head => appendTransitions head (MoreTransitions (locatedTransition birth)
          (afterActionOccurrence birth))) joined) (actionOccurrenceDecomposition birth))) **
        (cutCount cut, replace {p = \n => LT (transitionCount (cutPrefix cut)) n}
          (trans (sym (releaseAppendCount (cutPrefix cut) (MoreTransitions edge rest))) (cong transitionCount joined))
          (strictlyMore (transitionCount (cutPrefix cut)) (transitionCount rest)))))

    0 fromCells : {0 suffix : Transitions (cutState cut) (actionBeforeState birth)} ->
      (0 exact : OriginalCheckedCells owner child suffix) ->
      (0 joined : appendTransitions (cutPrefix cut) suffix = beforeActionOccurrence birth) ->
      (comp : Component key value world error **
        (site : LocatedActionOccurrence (OInsert child (ChildOf owner) comp) tape **
          (locatedActionOrdinal site = ordinal, LT (locatedActionOrdinal site) (locatedActionOrdinal birth))))
    fromCells (FiveChecked _ born _ _ _ _ ins begin finish retire remove comp _ label _ _ _ _ _) joined =
      fromHead born ins (MoreTransitions begin (MoreTransitions finish (MoreTransitions retire (MoreTransitions remove NoTransitions))))
        comp label joined
