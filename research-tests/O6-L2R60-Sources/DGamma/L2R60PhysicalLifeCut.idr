module DGamma.L2R60PhysicalLifeCut

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory

%default total
%unbound_implicits off

||| One contiguous physical Begin/Finish pair at native cuts of a tape.
||| The exact prefix and continuation retain all intervening checks.
public export
record PhysicalLifeCut {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key) (actor : name)
  {first, last : SystemState name key value world error} (trace : Transitions first last) where
  constructor MkPhysicalLifeCut
  lifeStart, lifeOpen, lifeThrough : SystemState name key value world error
  lifeBefore : Transitions first lifeStart
  lifeAfter : Transitions lifeThrough last
  0 lifeBeginCheck : checkedApplyAction @{ne} @{ke} (LBegin actor) lifeStart = Just (LBeginTag, lifeOpen)
  0 lifeFinishCheck : checkedApplyAction @{ne} @{ke} (LAdvance actor) lifeOpen = Just (LFinishTag, lifeThrough)
  0 lifeWholeSplit : trace = appendTransitions lifeBefore
    (MoreTransitions (Fired {before = lifeStart} {afterState = lifeOpen} ne ke (LBegin actor) LBeginTag lifeBeginCheck)
      (MoreTransitions (Fired {before = lifeOpen} {afterState = lifeThrough} ne ke (LAdvance actor) LFinishTag lifeFinishCheck) lifeAfter))
