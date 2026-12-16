module DGamma.L2R101ChildFrameStep

import DGamma.Calculus
import DGamma.L2R101ChildMark

%default total
%unbound_implicits off

||| Pure request syntax, indexing the two sides of one Child observation.
public export
data ChildFrameStep : (0 child : Component Bool (\_ => Unit) Unit String) ->
  ChildMark -> (Action Nat Bool (\_ => Unit) Unit String, RuleTag) -> ChildMark -> Type where
  FrameRoot : {0 child, moving : Component Bool (\_ => Unit) Unit String} -> {0 root : Nat} ->
    ChildFrameStep child UnreadChild (OInsert root Root moving, OInsertTag) UnreadChild
  FrameBirth : {0 child : Component Bool (\_ => Unit) Unit String} ->
    ChildFrameStep child UnreadChild (OInsert 5 (ChildOf 2) child, OInsertTag) FreshChild5
  FrameBegin : {0 child : Component Bool (\_ => Unit) Unit String} ->
    ChildFrameStep child FreshChild5 (LBegin 2, LBeginTag) FreshChild5
  FrameFinish : {0 child : Component Bool (\_ => Unit) Unit String} ->
    ChildFrameStep child FreshChild5 (LAdvance 2, LFinishTag) FreshChild5
  FrameRetire : {0 child : Component Bool (\_ => Unit) Unit String} ->
    ChildFrameStep child FreshChild5 (ORetire 5, ORetireTag) RetiredChild5
  FrameRemove : {0 child : Component Bool (\_ => Unit) Unit String} ->
    ChildFrameStep child RetiredChild5 (ORemove 5, ORemoveTag) UnreadChild
