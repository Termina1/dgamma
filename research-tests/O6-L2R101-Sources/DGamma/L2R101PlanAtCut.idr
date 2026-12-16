module DGamma.L2R101PlanAtCut

import Data.List
import Data.Maybe
import DGamma.Calculus
import DGamma.L2R93PacketSlot
import DGamma.L2R101ChildFrameStep
import DGamma.L2R101ChildMark
import DGamma.L2R101ChildWordPlan
import DGamma.L2R101CursorControls

%default total
%unbound_implicits off

||| Use the same Child core on both sides; the reached word begins with
||| the moved Root. This plan has no transition or replay authority.
export
0 planAtCut : (early : Bool) -> (root : Nat) -> (moving, child : Component Bool (\_ => Unit) Unit String) ->
  ChildWordPlan child UnreadChild
    ((if early then [(OInsert root Root moving, OInsertTag)] else []) ++
      ((OInsert 5 (ChildOf 2) child, OInsertTag) :: cursorControls (Just OwnerBegin)))
planAtCut False root moving child =
  FrameThen FrameBirth (FrameThen FrameBegin (FrameThen FrameFinish (FrameThen FrameRetire (FrameThen FrameRemove FrameEnd))))
planAtCut True root moving child = FrameThen FrameRoot
  (FrameThen FrameBirth (FrameThen FrameBegin (FrameThen FrameFinish (FrameThen FrameRetire (FrameThen FrameRemove FrameEnd)))))
