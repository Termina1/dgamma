module DGamma.L2R72ReachedSuffix

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.L2R13NativeSuffixFrames

%default total
%unbound_implicits off

||| Unlike a word replay, this suffix result retains both indexed trails
||| and the actual L2R13 frame for every successful old/new pair.
public export
record ReachedSuffix {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key)
  {oldStart, oldEnd : SystemState name key value world error}
  (oldRun : Transitions oldStart oldEnd) (newStart : SystemState name key value world error) where
  constructor MkReachedSuffix
  suffixEnd : SystemState name key value world error
  suffixRun : Transitions newStart suffixEnd
  suffixOriginalTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value oldRun
  suffixRestoredTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value suffixRun
  0 suffixFrames : NativeSuffixFrames ne ke oldRun suffixRun
  0 suffixWordMatch : nativeActionWord suffixOriginalTrail = nativeActionWord suffixRestoredTrail
