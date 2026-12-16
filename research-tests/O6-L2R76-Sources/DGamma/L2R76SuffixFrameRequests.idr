module DGamma.L2R76SuffixFrameRequests

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R75NativeRequests

%default total
%unbound_implicits off

||| Expose the checked action and tag alignment already enforced by the
||| two-sided native Root/Retire frames of the restoration.
export
0 suffixFrameRequests : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {a, b, c, d : SystemState name key value world error} -> {old : Transitions a b} -> {new : Transitions c d} ->
  NativeSuffixFrames ne ke old new -> nativeRequests old = nativeRequests new
suffixFrameRequests SuffixFramesEnd = Refl
suffixFrameRequests (SuffixFramesRoot actor comp _ _ _ _ rest) =
  cong ((OInsert actor Root comp, OInsertTag) ::) (suffixFrameRequests rest)
suffixFrameRequests (SuffixFramesRetire actor tag _ _ _ rest) = cong ((ORetire actor, tag) ::) (suffixFrameRequests rest)
