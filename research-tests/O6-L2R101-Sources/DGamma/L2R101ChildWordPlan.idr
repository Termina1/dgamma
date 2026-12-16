module DGamma.L2R101ChildWordPlan

import Data.List
import DGamma.Calculus
import DGamma.L2R101ChildFrameStep
import DGamma.L2R101ChildMark

%default total
%unbound_implicits off

||| Pure finite plan for a word already observed on a native tape. This
||| does not assert that any request is admitted or that an edge exists.
public export
data ChildWordPlan : (0 child : Component Bool (\_ => Unit) Unit String) ->
  ChildMark -> List (Action Nat Bool (\_ => Unit) Unit String, RuleTag) -> Type where
  FrameEnd : {0 child : Component Bool (\_ => Unit) Unit String} -> {0 mark : ChildMark} -> ChildWordPlan child mark []
  FrameThen : {0 child : Component Bool (\_ => Unit) Unit String} -> {0 mark, next : ChildMark} ->
    {0 request : (Action Nat Bool (\_ => Unit) Unit String, RuleTag)} ->
    {0 later : List (Action Nat Bool (\_ => Unit) Unit String, RuleTag)} ->
    ChildFrameStep child mark request next -> ChildWordPlan child next later -> ChildWordPlan child mark (request :: later)
