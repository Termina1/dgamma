module DGamma.L2R85FourCutCheckedRoot

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R4InsertReplay
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R76FourCutRemove
import DGamma.L2R85FourCutFresh
import DGamma.L2R85FourCutProvisionGuard

%default total
%unbound_implicits off

||| Actually produce the checked Root at the physical count-four cut.
||| Source well-formedness is the original Retire's checked postcondition.
export
0 fourCutCheckedRoot :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (cut : MixedPacketCut actual (FS (FS (FS FZ)))) ->
  CheckedSnapshotStep Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual)))
    (segmentState cut) OInsertTag (MkRuntimeSnapshot (worldState (segmentState cut))
      (Bind (passageRoot (reachedPassage actual)) (freshFiber (passageComponent (reachedPassage actual)) Root) ::
        bindings (registry (segmentState cut))))
fourCutCheckedRoot actual cut = build (segmentState cut) (fourCutFresh actual cut) (fourCutProvisionGuard actual cut)
  (replace {p = \state => registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} state = True}
    (sym (mkDPairInjectiveFst (fourCutRemove actual cut)))
    (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 5)
      (oldFamily actual 3) (oldFamily actual 4) ORetireTag (retireEdge (passageOldPacket (reachedPassage actual)))))
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    0 build : (source : St) ->
      (0 absent : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
        {value = \_ => Unit} (passageRoot (reachedPassage actual)) (registry source) = Nothing) ->
      (0 provisionOK : provisionsDisjointFrom @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit}
        {error = String} {value = \_ => Unit} (componentProvisions (passageComponent (reachedPassage actual)))
          (bindings (registry source)) = True) ->
      (0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} source = True) ->
      CheckedSnapshotStep Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
        (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual)))
        source OInsertTag (MkRuntimeSnapshot (worldState source)
          (Bind (passageRoot (reachedPassage actual)) (freshFiber (passageComponent (reachedPassage actual)) Root) ::
            bindings (registry source)))
    build (MkSystemState ambient cells) absent provisionOK valid =
      checkedInsertAtNativeGuards (fst fixtureDictionaries) (snd fixtureDictionaries) (passageRoot (reachedPassage actual))
        Root (passageComponent (reachedPassage actual)) ambient cells absent provisionOK valid
