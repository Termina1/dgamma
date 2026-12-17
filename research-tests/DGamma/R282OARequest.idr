module DGamma.R282OARequest

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R280LeftNextCell

%default total
%unbound_implicits off

||| One original indexed pair in the fixed selected blocks. The members
||| point into the actual body and opening-inclusive traces, respectively.
||| No reached tape or independent copy of either action is input here.
public export
record R282OARequest
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key} {leftOwner, rightOwner : name}
  {first, sourceLast : SystemState name key value world error}
  {source : Transitions first sourceLast}
  (leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source)
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) where
  constructor MkR282OARequest
  0 leftBefore : SystemState name key value world error
  0 leftAfter : SystemState name key value world error
  0 rightBefore : SystemState name key value world error
  0 rightAfter : SystemState name key value world error
  0 originalLeft : Transition leftBefore leftAfter
  0 originalRight : Transition rightBefore rightAfter
  0 originalLeftMember : OccursIn originalLeft (blockBody leftBlock)
  0 originalRightMember : OccursIn originalRight (actorBlockTrace rightBlock)
  0 originalRoute : R280LeftNextCell leftBlock rightBlock originalLeft originalRight originalLeftMember originalRightMember
