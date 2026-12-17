module DGamma.L2R100NativePacketTape

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R75NativeRequests

%default total
%unbound_implicits off

||| The complete reached six-edge segment. The checked edges themselves
||| live in the tape; the word records their action and native rule tag.
public export
record NativePacketTape (ne : DecEq Nat) (ke : DecEq Bool) (root : Nat)
    (moving, child : Component Bool (\_ => Unit) Unit String)
    (start, late : SystemState Nat Bool (\_ => Unit) Unit String) where
  constructor MkNativePacketTape
  removalState : SystemState Nat Bool (\_ => Unit) Unit String
  reachedSegment : Transitions start removalState
  0 reachedWord : nativeRequests reachedSegment =
    [(OInsert root Root moving, OInsertTag),
     (OInsert 5 (ChildOf 2) child, OInsertTag),
     (LBegin 2, LBeginTag), (LAdvance 2, LFinishTag),
     (ORetire 5, ORetireTag), (ORemove 5, ORemoveTag)]
  0 removalSnapshot : runtimeSnapshot late = runtimeSnapshot removalState
  0 removalValid : registryWellFormed @{ne} @{ke} removalState = True
