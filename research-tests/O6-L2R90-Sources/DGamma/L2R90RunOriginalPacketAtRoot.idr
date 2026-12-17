module DGamma.L2R90RunOriginalPacketAtRoot

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Nat
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R72CheckedRetiredRow
import DGamma.L2R72PacketStates
import DGamma.L2R72ReachedPacket
import DGamma.L2R85CheckedInsertGuards
import DGamma.L2R86RootOverlay
import DGamma.L2R90ChildRootFrame
import DGamma.L2R90ChildRootLookup
import DGamma.L2R90RunChildBirth
import DGamma.L2R90RunChildRemove
import DGamma.L2R90RunChildRetire
import DGamma.L2R90RunPacketControls

%default total
%unbound_implicits off

||| Produce the native five-edge packet from the exact old packet and the
||| already checked earlier Root. No restored packet is assumed. The only
||| additional name exclusions are 2 and 5, and both are explicit here.
export
runOriginalPacketAtRoot :
  (old : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) -> (packet : CoreNativePacket old) ->
  (root : Nat) -> (comp : Component Bool (\_ => Unit) Unit String) ->
  (0 notOwner : Not (root = 2)) -> (0 notChild : Not (root = 5)) ->
  (early : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 inserted : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert root Root comp) (old 0) = Just (OInsertTag, early)) ->
  Subset (ReachedPacket early) (\reached => runtimeSnapshot (childRemoved reached) = rootOverlay root comp (runtimeSnapshot (old 5)))
runOriginalPacketAtRoot old packet root comp notOwner notChild early inserted =
  case runChildBirth root comp (old 0) (old 1) early notChild notOwner (insertEdge packet) inserted of
    Element one evidence => controls one (fst evidence) (snd evidence)
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    row : Fiber Nat Bool (\_ => Unit) Unit String
    row = freshFiber (smallComponent False) (ChildOf 2)

    0 absent : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} root (registry (old 0)) = Nothing
    absent = fst (checkedInsertGuards (fst fixtureDictionaries) (snd fixtureDictionaries) root Root comp (old 0) early inserted)

    controls : (one : St) ->
      (0 born : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
        (OInsert 5 (ChildOf 2) (smallComponent False)) early = Just (OInsertTag, one)) ->
      (0 initial : ChildRootFrame root comp row (old 1) one) ->
      Subset (ReachedPacket early) (\reached => runtimeSnapshot (childRemoved reached) = rootOverlay root comp (runtimeSnapshot (old 5)))
    controls one born initial = runPacketControls old packet root notOwner notChild one absent initial
      (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries)
        (OInsert 5 (ChildOf 2) (smallComponent False)) early one OInsertTag born) continue
      where
        continue : (two, three : St) ->
          (0 began : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin 2) one = Just (LBeginTag, two)) ->
          (0 finished : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
            (LAdvance 2) two = Just (LFinishTag, three)) ->
          (0 frame : ChildRootFrame root comp row (old 3) three) ->
          Subset (ReachedPacket early) (\reached => runtimeSnapshot (childRemoved reached) = rootOverlay root comp (runtimeSnapshot (old 5)))
        continue two three began finished frame =
          case runChildRetire notChild (old 3) (old 4) three (retireSource packet) (retireEdge packet) frame
              (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) two three LFinishTag finished) of
            Element four evidence => remove four (fst evidence) (snd evidence)
          where
            0 retireFound : lookupFiber @{fst fixtureDictionaries} 5 (registry three) = Just row
            retireFound = trans (childRootLookup 5 root (\same => notChild (sym same)) (old 3) three frame) (retireSource packet)

            remove : (four : St) -> (0 retired : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
              (ORetire 5) three = Just (ORetireTag, four)) ->
              (0 retiredFrame : ChildRootFrame root comp (retireFiber row) (old 4) four) ->
              Subset (ReachedPacket early) (\reached => runtimeSnapshot (childRemoved reached) = rootOverlay root comp (runtimeSnapshot (old 5)))
            remove four retired retiredFrame =
              case runChildRemove notChild (old 4) (old 5) four (removeSource packet) (removeEdge packet) retiredFrame
                  (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 5) three four ORetireTag retired) of
                Element five evidence => Element (MkReachedPacket one two three four five
                  (MkCoreNativePacket born began finished retired (fst evidence) retireFound
                    (checkedRetiredRow (fst fixtureDictionaries) (snd fixtureDictionaries) 5 three four row retireFound retired))) (snd evidence)
