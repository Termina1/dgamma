module DGamma.L2R91BackwardPacketFreshness

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R85CheckedForeignLookup

%default total
%unbound_implicits off

||| Follow the original five checked foreign edges backwards, in tape order
||| from Remove to Child Insert. No relocated result is involved.
export
0 backwardPacketFreshness :
  (old : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) -> (packet : CoreNativePacket old) ->
  (root : Nat) -> (0 notOwner : Not (root = 2)) -> (0 notChild : Not (root = 5)) ->
  (0 late : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} root (registry (old 5)) = Nothing) ->
  lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} root (registry (old 0)) = Nothing
backwardPacketFreshness old packet root notOwner notChild late =
  trans (sym (checkedForeignLookup (fst fixtureDictionaries) (snd fixtureDictionaries) root
    (OInsert 5 (ChildOf 2) (smallComponent False)) OInsertTag (old 0) (old 1) notChild (insertEdge packet)))
  (trans (sym (checkedForeignLookup (fst fixtureDictionaries) (snd fixtureDictionaries) root
    (LBegin 2) LBeginTag (old 1) (old 2) notOwner (beginEdge packet)))
  (trans (sym (checkedForeignLookup (fst fixtureDictionaries) (snd fixtureDictionaries) root
    (LAdvance 2) LFinishTag (old 2) (old 3) notOwner (finishEdge packet)))
  (trans (sym (checkedForeignLookup (fst fixtureDictionaries) (snd fixtureDictionaries) root
    (ORetire 5) ORetireTag (old 3) (old 4) notChild (retireEdge packet)))
  (trans (sym (checkedForeignLookup (fst fixtureDictionaries) (snd fixtureDictionaries) root
    (ORemove 5) ORemoveTag (old 4) (old 5) notChild (removeEdge packet))) late))))
