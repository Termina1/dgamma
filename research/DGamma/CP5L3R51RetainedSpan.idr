module DGamma.CP5L3R51RetainedSpan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R51MeasuredPrefix
import DGamma.CP5L3R51OffsetBoundary
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Factor the exact prefix up to the selected yield at its last own
||| program boundary. The intervening edges may include the own retirement
||| permitted by the R48 Frame constructor, but not another own Yield.
public export
record L3R51RetainedSpan
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key) (actor : name)
  (component : Component key value world error)
  (view : View name (dependencies (componentDependencies component)))
  {start, origin : SystemState name key value world error}
  (0 actualPrefix : Transitions start origin) (offset : Nat) where
  constructor MkL3R51RetainedSpan
  0 anchorCut : SystemState name key value world error
  0 priorTape : Transitions start anchorCut
  0 frameTape : Transitions anchorCut origin
  0 prefixSplit : appendTransitions priorTape frameTape = actualPrefix
  0 lastOwnBoundary : L3R51OffsetBoundary nameEq keyEq actor component view priorTape offset
  0 frameWidth : Nat
  0 measuredFrames : L3R51MeasuredPrefix
    (\edge => Either (Not (actor = actionOwner (transitionAction edge))) (transitionAction edge = ORetire actor))
    frameTape frameWidth
