module DGamma.L2R66OldRootControls

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66RosterErase

%default total
%unbound_implicits off

||| Only the old Root4 controls. Neither an owner6 birth nor a subsequent
||| declaration guard is a field. The latter must be derived separately.
public export
record OldRootControls (start : SystemState Nat Bool (\_ => Unit) Unit String) where
  constructor MkOldRootControls
  oldMarked : SystemState Nat Bool (\_ => Unit) Unit String
  oldCleared : SystemState Nat Bool (\_ => Unit) Unit String
  0 markedEdge : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (ORetire 4) start = Just (ORetireTag, oldMarked)
  0 clearedEdge : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (ORemove 4) oldMarked = Just (ORemoveTag, oldCleared)
  0 clearedRoster : declarationRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    (bindings (registry oldCleared)) =
    rosterErase (fst fixtureDictionaries) 4
      (declarationRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
        (bindings (registry start)))
