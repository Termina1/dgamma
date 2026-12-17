module DGamma.L2R76RemoveLateRoot

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut

%default total
%unbound_implicits off

||| Exact delayed Root, at the end of the original Remove. Its checked
||| witness is the R72 decomposition, not a reconstruction from a label.
public export
0 removeLateRoot : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> Transition (oldFamily actual 5) (lateRootState (restoredSquare actual))
removeLateRoot actual = Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
  (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual))) OInsertTag
  (nativeLateRoot (restoredSquare actual))
