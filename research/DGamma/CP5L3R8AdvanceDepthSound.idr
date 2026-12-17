module DGamma.CP5L3R8AdvanceDepthSound

import DGamma.Calculus
import DGamma.CP5L3R8AdvanceDepth
import DGamma.CP5L3R8AdvanceYieldCursor
import DGamma.CP5L3R8CursorDepthValid
import Data.List

%default total
%unbound_implicits off

||| Dropping the native head increases the witnessed depth by exactly one.
export
0 l3r8AdvanceDepthSound : (tag : RuleTag) -> (depth : Nat) ->
  (observed : Maybe (List (Maybe Nat), List (Maybe Nat))) -> L3R8CursorDepthValid depth observed ->
  L3R8CursorDepthValid (l3r8AdvanceDepth tag depth) (l3r8AdvanceYieldCursor tag observed)
l3r8AdvanceDepthSound LIterTag depth (Just (fullWord, _ :: remaining)) exact =
  trans (sym (dropFusion 1 depth fullWord)) (cong (drop 1) exact)
l3r8AdvanceDepthSound LIterTag _ (Just (_, [])) _ = ()
l3r8AdvanceDepthSound LIterTag _ Nothing _ = ()
l3r8AdvanceDepthSound OInsertTag _ _ _ = ()
l3r8AdvanceDepthSound ORetireTag _ _ _ = ()
l3r8AdvanceDepthSound ORemoveTag _ _ _ = ()
l3r8AdvanceDepthSound LBeginTag _ _ _ = ()
l3r8AdvanceDepthSound LFinishTag _ _ _ = ()
l3r8AdvanceDepthSound LRaiseTag _ _ _ = ()
l3r8AdvanceDepthSound LDivertTag _ _ _ = ()
l3r8AdvanceDepthSound LLeaveTag _ _ _ = ()
l3r8AdvanceDepthSound LUnloadTag _ _ _ = ()
