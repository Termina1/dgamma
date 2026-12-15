module DGamma.L2R72KeylessPacketRemoval

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R2SmallStates
import DGamma.L2R6ForcedScan
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore

%default total
%unbound_implicits off

||| The inherited packet's real child5 Remove cannot seed any component:
||| its source row owns no declared provisions. This refers to one event,
||| not to earlier releases, later roots, or another attached grammar.
export
0 keylessPacketRemoval :
  (states : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) -> (packet : CoreNativePacket states) ->
  (root : Component Bool (\_ => Unit) Unit String) ->
  ownChildReleaseStep (fst fixtureDictionaries) (snd fixtureDictionaries) root (states 4) (ORemove 5) = False
keylessPacketRemoval states packet root = rewrite removeSource packet in Refl
