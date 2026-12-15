module DGamma.L2R89ReachedRemovalValid

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R72PacketStates
import DGamma.L2R72ReachedPacket

%default total
%unbound_implicits off

||| Validity at the suffix entry follows from the actual checked Remove,
||| not an independently supplied invariant on the reached state.
export
0 reachedRemovalValid :
  {early : SystemState Nat Bool (\_ => Unit) Unit String} -> (packet : ReachedPacket early) ->
  registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (childRemoved packet) = True
reachedRemovalValid packet = checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries)
  (ORemove 5) (childRetired packet) (childRemoved packet) ORemoveTag (removeEdge (reachedPacket packet))
