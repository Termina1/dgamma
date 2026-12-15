module DGamma.L2R72ReplayPacket

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R66CheckedForeignRow
import DGamma.L2R72CheckedAt
import DGamma.L2R72CheckedInsertedRow
import DGamma.L2R72CheckedRetiredRow
import DGamma.L2R72EvaluateExpected
import DGamma.L2R72PacketStates
import DGamma.L2R72ReachedPacket

%default total
%unbound_implicits off

||| Start from the state actually reached by the earlier Root. Replay the
||| inherited five-edge grammar; reject at the first unaccepted action/tag.
||| The Retire and Remove source rows are consequences of native operations.
export
replayPacket : (source : SystemState Nat Bool (\_ => Unit) Unit String) ->
  Either (Fin 5) (ReachedPacket source)
replayPacket source =
  case evaluateExpected (fst fixtureDictionaries) (snd fixtureDictionaries)
    (OInsert 5 (ChildOf 2) (smallComponent False)) source OInsertTag of
    Left _ => Left FZ
    Right (one ** inserted) => case evaluateExpected (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LBegin 2) one LBeginTag of
      Left _ => Left (FS FZ)
      Right (two ** began) => case evaluateExpected (fst fixtureDictionaries) (snd fixtureDictionaries)
        (LAdvance 2) two LFinishTag of
        Left _ => Left (FS (FS FZ))
        Right (three ** finished) => case evaluateExpected (fst fixtureDictionaries) (snd fixtureDictionaries)
          (ORetire 5) three ORetireTag of
          Left _ => Left (FS (FS (FS FZ)))
          Right (four ** retired) => case evaluateExpected (fst fixtureDictionaries) (snd fixtureDictionaries)
            (ORemove 5) four ORemoveTag of
            Left _ => Left (FS (FS (FS (FS FZ))))
            Right (five ** removed) => Right (MkReachedPacket one two three four five
              (MkCoreNativePacket inserted began finished retired removed
                (beforeRetire one two three inserted began finished)
                (checkedRetiredRow (fst fixtureDictionaries) (snd fixtureDictionaries) 5 three four
                  (freshFiber (smallComponent False) (ChildOf 2))
                  (beforeRetire one two three inserted began finished) retired)))
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    0 apart : Not (the Nat 5 = 2)
    apart Refl impossible

    0 beforeRetire : (one, two, three : St) ->
      (0 born : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
        (OInsert 5 (ChildOf 2) (smallComponent False)) source = Just (OInsertTag, one)) ->
      (0 began : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
        (LBegin 2) one = Just (LBeginTag, two)) ->
      (0 finished : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
        (LAdvance 2) two = Just (LFinishTag, three)) ->
      lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
        @{fst fixtureDictionaries} 5 (registry three) = Just (freshFiber (smallComponent False) (ChildOf 2))
    beforeRetire one two three born began finished =
      trans (checkedForeignRow (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (LAdvance 2) LFinishTag two three apart finished)
        (trans (checkedForeignRow (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (LBegin 2) LBeginTag one two apart began)
          (checkedInsertedRow (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (ChildOf 2) (smallComponent False) source one born))
