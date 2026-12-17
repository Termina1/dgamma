module DGamma.L2R61PrependLocatedActionCount

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R18ReleaseInterval

%default total
%unbound_implicits off

||| Lift an oriented located action to a longer tape with its exact
||| native ordinal. This operates on action occurrences, not a projection
||| of an opaque physical-life-cut producer.
export
0 prependLocatedActionCount : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, mid, last : SystemState name key value world error} -> {tail : Transitions mid last} ->
  {act : Action name key value world error} ->
  (past : Transitions first mid) -> (occurrence : LocatedActionOccurrence act tail) ->
  (lifted : LocatedActionOccurrence act (appendTransitions past tail) **
    locatedActionOrdinal lifted = transitionCount past + locatedActionOrdinal occurrence)
prependLocatedActionCount past (MkLocatedActionOccurrence start reached prior step after actual whole) =
  (MkLocatedActionOccurrence start reached (appendTransitions past prior) step after actual
    (trans (appendTransitionsAssociative past prior (MoreTransitions step after)) (cong (appendTransitions past) whole)) **
      releaseAppendCount past prior)
