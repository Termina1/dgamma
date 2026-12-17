module DGamma.L2R74NativeWindowFull

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R22SelectedObservations
import DGamma.L2R23SelectedPhase
import DGamma.L2R32PhysicalCuts

%default total
%unbound_implicits off

||| Native window algebra: split an indexed history followed by the empty
||| tape. The entire extra budget is consumed by that empty right segment.
export
0 nativeWindowFull : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (seed : Component key value world error) ->
  {first, final : SystemState name key value world error} ->
  (run : Transitions first final) -> (offset, extra : Nat) ->
  nativeReleaseWindow ne ke seed offset (transitionCount run + extra) run =
  nativeReleaseWindow ne ke seed offset (transitionCount run) run
nativeWindowFull ne ke seed {final} run offset extra =
  trans (sym (cong (nativeReleaseWindow ne ke seed offset (transitionCount run + extra)) (appendNoTransitionsRight run)))
    (trans (releaseWindowAppendExact ne ke seed offset extra run NoTransitions)
      (trans (cong (nativeReleaseWindow ne ke seed offset (transitionCount run) run ++) (empty extra))
        (appendNilRightNeutral (nativeReleaseWindow ne ke seed offset (transitionCount run) run))))
  where
    0 empty : (fuel : Nat) -> nativeReleaseWindow ne ke seed (transitionCount run + offset) fuel (NoTransitions {state = final}) = []
    empty Z = Refl
    empty (S _) = Refl
