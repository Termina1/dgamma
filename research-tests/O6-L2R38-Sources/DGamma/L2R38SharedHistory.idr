module DGamma.L2R38SharedHistory

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R23ChainWord
import DGamma.L2R33RegistrationPrefix
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R35TailDiscipline
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The changed tail is a physical suffix of this exact shared stem,
||| with no generated registration. Its re-association is owned here.
public export
record SharedNoChildFrame {0 start, cut, end : SystemState Nat Bool (\key => Unit) Unit String}
  (0 shared : Transitions start cut) (0 full : Transitions start end) where
  constructor MkSharedNoChildFrame
  changedTail : Transitions cut end
  0 sharedSplit : appendTransitions shared changedTail = full
  0 changedTailChildFree : All (\a => nonChildInsert a = True) (chainWord changedTail)

||| Extend the provenance split by a checked lifecycle, not by a
||| matching word. The old shared prefix is literally unchanged.
export
0 appendNoChildFrameLife : {0 start, sharedCut, cut, end : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 shared : Transitions start sharedCut} -> {0 earlier : Transitions start cut} -> {0 roster : List Nat} ->
  (frame : SharedNoChildFrame shared earlier) ->
  (life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) roster cut end) ->
  SharedNoChildFrame shared (appendTransitions earlier (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))
appendNoChildFrameLife {shared} frame life = MkSharedNoChildFrame
  (appendTransitions (changedTail frame) ext)
  (trans (sym (appendTransitionsAssociative shared (changedTail frame) ext))
    (cong (\first => appendTransitions first ext) (sharedSplit frame)))
  (appendChildFree (changedTail frame) ext (changedTailChildFree frame) clean)
  where
    0 ext : Transitions cut end
    ext = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life
    0 clean : All (\a => nonChildInsert a = True) (chainWord ext)
    clean = snd (snd (leafLifeDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing])
      (fst fixtureDictionaries) (snd fixtureDictionaries) life))

||| On the two actual new paths, every generated birth is matched at
||| its physical shared occurrence. No generation is withdrawn; removed
||| endpoint cells do not erase either original birth.
export
0 generationHistoryFromFrames : {0 start, cut, aEnd, bEnd : SystemState Nat Bool (\key => Unit) Unit String} ->
  (shared : Transitions start cut) -> {0 original : Transitions start aEnd} -> {0 reached : Transitions start bEnd} ->
  (left : SharedNoChildFrame shared original) -> (right : SharedNoChildFrame shared reached) ->
  CanonicalRegistrationCorrespondence original reached []
generationHistoryFromFrames shared {reached} left right =
  replace {p = \first => CanonicalRegistrationCorrespondence first reached []} (sharedSplit left)
    (replace {p = \second => CanonicalRegistrationCorrespondence (appendTransitions shared (changedTail left)) second []} (sharedSplit right)
      (sharedRegistrationCorrespondence shared (changedTail left) (changedTail right)
        (changedTailChildFree left) (changedTailChildFree right)))
