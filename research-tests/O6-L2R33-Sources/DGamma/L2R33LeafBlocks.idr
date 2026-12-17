module DGamma.L2R33LeafBlocks

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R33ActivationReplay
import Data.List
import Decidable.Equality

import DGamma.L2R33BlockObservations

%default total
%unbound_implicits off

public export
firstLeafTrace : {0 source : SystemState Nat Bool (\key => Unit) Unit String} ->
  (ext : LeafActivations source) -> Transitions source (afterFinish4 ext)
firstLeafTrace ext =
  MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 4) LBeginTag (begin4Checked ext))
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 4) LFinishTag (finish4Checked ext)) NoTransitions)

public export
secondLeafTrace : {0 source : SystemState Nat Bool (\key => Unit) Unit String} ->
  (ext : LeafActivations source) -> Transitions (afterFinish4 ext) (afterFinish5 ext)
secondLeafTrace ext =
  MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 5) LBeginTag (begin5Checked ext))
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 5) LFinishTag (finish5Checked ext)) NoTransitions)

export
0 noFirstLeafLifeDuringSecond : {0 source : SystemState Nat Bool (\key => Unit) Unit String} ->
  (ext : LeafActivations source) -> NoLifecycleBy 4 (secondLeafTrace ext)
noFirstLeafLifeDuringSecond ext = NoLifecycleByStep _ _ (\_, eq => case eq of Refl impossible)
  (NoLifecycleByStep _ _ (\_, eq => case eq of Refl impossible) NoLifecycleByEnd)

export
0 noSecondLeafLifeDuringFirst : {0 source : SystemState Nat Bool (\key => Unit) Unit String} ->
  (ext : LeafActivations source) -> NoLifecycleBy 5 (firstLeafTrace ext)
noSecondLeafLifeDuringFirst ext = NoLifecycleByStep _ _ (\_, eq => case eq of Refl impossible)
  (NoLifecycleByStep _ _ (\_, eq => case eq of Refl impossible) NoLifecycleByEnd)

export
0 appendNoActorLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, cut, end : SystemState name key value world error} -> {actor : name} ->
  {0 front : Transitions first cut} -> {tail : Transitions cut end} ->
  NoLifecycleBy actor front -> NoLifecycleBy actor tail -> NoLifecycleBy actor (appendTransitions front tail)
appendNoActorLife NoLifecycleByEnd after = after
appendNoActorLife {tail} (NoLifecycleByStep step rest other earlier) after =
  NoLifecycleByStep step (appendTransitions rest tail) other (appendNoActorLife earlier after)

||| Production Root4 block: its sole body edge is the actual L-Finish, and
||| Root5's following packet contains no later lifecycle for Root4.
export
0 leaf4Block : {0 first, source : SystemState Nat Bool (\key => Unit) Unit String} ->
  (past : Transitions first source) -> (ext : LeafActivations source) ->
  (0 earlier : NoLifecycleBy 4 past) -> (0 obs : LeafBlockObservations ext) ->
  LocatedOpenEpisodeBlock Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 4
    (appendTransitions past (activationTrace ext))
leaf4Block {source} past ext earlier obs = MkLocatedOpenEpisodeBlock source (afterBegin4 ext) (afterFinish4 ext)
  past (MkBeginStep (begin4Checked ext)) (MoreTransitions finish NoTransitions)
  (InstalledStep (LAdvance 4) LFinishTag (finish4Checked ext) NoTransitions (opened4Installed obs) (InstalledEnd (finished4Installed obs)))
  (ActorWithoutForcedRoots (MoreTransitions finish NoTransitions) (CoreLifecycleStep finish NoTransitions Refl Refl CoreLifecycleEnd))
  (secondLeafTrace ext) earlier (noFirstLeafLifeDuringSecond ext) (final4Active obs) Refl
  where
    0 finish : Transition (afterBegin4 ext) (afterFinish4 ext)
    finish = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 4) LFinishTag (finish4Checked ext)

||| Production Root5 block. The prefix includes the entire actual Root4
||| episode; there are no later edges at all after the genuine Root5 finish.
export
0 leaf5Block : {0 first, source : SystemState Nat Bool (\key => Unit) Unit String} ->
  (past : Transitions first source) -> (ext : LeafActivations source) ->
  (0 earlier : NoLifecycleBy 5 past) -> (0 obs : LeafBlockObservations ext) ->
  LocatedOpenEpisodeBlock Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 5
    (appendTransitions past (activationTrace ext))
leaf5Block past ext earlier obs = MkLocatedOpenEpisodeBlock (afterFinish4 ext) (afterBegin5 ext) (afterFinish5 ext)
  (appendTransitions past (firstLeafTrace ext)) (MkBeginStep (begin5Checked ext)) (MoreTransitions finish NoTransitions)
  (InstalledStep (LAdvance 5) LFinishTag (finish5Checked ext) NoTransitions (opened5Installed obs) (InstalledEnd (finished5Installed obs)))
  (ActorWithoutForcedRoots (MoreTransitions finish NoTransitions) (CoreLifecycleStep finish NoTransitions Refl Refl CoreLifecycleEnd))
  NoTransitions (appendNoActorLife earlier (noSecondLeafLifeDuringFirst ext)) NoLifecycleByEnd (final5Active obs)
  (appendTransitionsAssociative past (firstLeafTrace ext) (secondLeafTrace ext))
  where
    0 finish : Transition (afterBegin5 ext) (afterFinish5 ext)
    finish = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 5) LFinishTag (finish5Checked ext)

||| Append only to the post-block segment. The old opening, installed body
||| and actual attached grammar proof remain unchanged.
export
0 appendOpenBlock : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {0 first, cut, end : SystemState name key value world error} ->
  {0 past : Transitions first cut} -> (opened : LocatedOpenEpisodeBlock name key world error value ne ke actor past) ->
  (extra : Transitions cut end) -> (0 noMore : NoLifecycleBy actor extra) ->
  (0 finalActive : supportedActiveAt @{ne} actor end = True) ->
  LocatedOpenEpisodeBlock name key world error value ne ke actor (appendTransitions past extra)
appendOpenBlock opened extra noMore finalActive = MkLocatedOpenEpisodeBlock
  (blockPreStart opened) (blockStart opened) (blockEnd opened) (traceBeforeBlock opened) (blockOpening opened)
  (blockBody opened) (blockBodyInstalled opened) (blockActorOnly opened)
  (appendTransitions (traceAfterBlock opened) extra) (noEarlierLifecycle opened)
  (appendNoActorLife (noLaterLifecycle opened) noMore) finalActive
  (trans (cong (\segment => appendTransitions (traceBeforeBlock opened) (MoreTransitions (beginTransition (blockOpening opened)) segment))
      (sym (appendTransitionsAssociative (blockBody opened) (traceAfterBlock opened) extra)))
    (trans (sym (appendTransitionsAssociative (traceBeforeBlock opened)
      (MoreTransitions (beginTransition (blockOpening opened)) (appendTransitions (blockBody opened) (traceAfterBlock opened))) extra))
      (cong (\run => appendTransitions run extra) (blockDecomposition opened))))

export
0 noParentLifeInActivation : {0 source : SystemState Nat Bool (\key => Unit) Unit String} ->
  (ext : LeafActivations source) -> NoLifecycleBy 0 (activationTrace ext)
noParentLifeInActivation ext = NoLifecycleByStep _ _ (\_, eq => case eq of Refl impossible)
  (NoLifecycleByStep _ _ (\_, eq => case eq of Refl impossible)
  (NoLifecycleByStep _ _ (\_, eq => case eq of Refl impossible)
  (NoLifecycleByStep _ _ (\_, eq => case eq of Refl impossible) NoLifecycleByEnd)))

||| Factor an arbitrary suffix through an already located block's exact
||| old post-block segment. This is native append algebra, not word order.
0 oldBlockThrough : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {0 first, cut, end : SystemState name key value world error} ->
  {0 past : Transitions first cut} -> (block : LocatedOpenEpisodeBlock name key world error value ne ke actor past) ->
  (tail : Transitions cut end) -> appendTransitions past tail = appendTransitions
    (appendTransitions (traceBeforeBlock block) (MoreTransitions (beginTransition (blockOpening block)) (blockBody block)))
    (appendTransitions (traceAfterBlock block) tail)
oldBlockThrough block tail =
  trans (cong (\run => appendTransitions run tail) (sym (blockDecomposition block)))
    (trans (appendTransitionsAssociative (traceBeforeBlock block)
        (MoreTransitions (beginTransition (blockOpening block)) (appendTransitions (blockBody block) (traceAfterBlock block))) tail)
      (trans (cong (\body => appendTransitions (traceBeforeBlock block) (MoreTransitions (beginTransition (blockOpening block)) body))
          (appendTransitionsAssociative (blockBody block) (traceAfterBlock block) tail))
        (sym (appendTransitionsAssociative (traceBeforeBlock block)
          (MoreTransitions (beginTransition (blockOpening block)) (blockBody block)) (appendTransitions (traceAfterBlock block) tail)))))

||| Root4 physically opens after the entire parent's attached block.
export
0 parentBeforeLeaf4 : {0 first, source : SystemState Nat Bool (\key => Unit) Unit String} ->
  (past : Transitions first source) ->
  (parent : LocatedOpenEpisodeBlock Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 past) ->
  (ext : LeafActivations source) -> (0 early4 : NoLifecycleBy 4 past) -> (0 obs : LeafBlockObservations ext) ->
  BlockBefore Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendTransitions past (activationTrace ext)) 0 4
    (appendOpenBlock parent (activationTrace ext) (noParentLifeInActivation ext) (final0Active obs)) (leaf4Block past ext early4 obs)
parentBeforeLeaf4 past parent ext early4 obs = MkBlockBefore (traceAfterBlock parent)
  (oldBlockThrough parent (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 4) LBeginTag (begin4Checked ext)) NoTransitions))

||| Root5 physically opens after the same parent block and the full Root4
||| episode. The intervening trace is the actual old tail plus that episode.
export
0 parentBeforeLeaf5 : {0 first, source : SystemState Nat Bool (\key => Unit) Unit String} ->
  (past : Transitions first source) ->
  (parent : LocatedOpenEpisodeBlock Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 past) ->
  (ext : LeafActivations source) -> (0 early5 : NoLifecycleBy 5 past) -> (0 obs : LeafBlockObservations ext) ->
  BlockBefore Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendTransitions past (activationTrace ext)) 0 5
    (appendOpenBlock parent (activationTrace ext) (noParentLifeInActivation ext) (final0Active obs)) (leaf5Block past ext early5 obs)
parentBeforeLeaf5 past parent ext early5 obs = MkBlockBefore (appendTransitions (traceAfterBlock parent) (firstLeafTrace ext))
  (trans (appendTransitionsAssociative past (firstLeafTrace ext) opening5)
    (trans (oldBlockThrough parent (appendTransitions (firstLeafTrace ext) opening5))
      (cong (appendTransitions (appendTransitions (traceBeforeBlock parent)
        (MoreTransitions (beginTransition (blockOpening parent)) (blockBody parent))))
        (sym (appendTransitionsAssociative (traceAfterBlock parent) (firstLeafTrace ext) opening5)))))
  where
    0 opening5 : Transitions (afterFinish4 ext) (afterBegin5 ext)
    opening5 = MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 5) LBeginTag (begin5Checked ext)) NoTransitions

||| The two leaf packets are contiguous at their exact shared reached cut.
export
0 leaf4BeforeLeaf5 : {0 first, source : SystemState Nat Bool (\key => Unit) Unit String} ->
  (past : Transitions first source) -> (ext : LeafActivations source) ->
  (0 early4 : NoLifecycleBy 4 past) -> (0 early5 : NoLifecycleBy 5 past) -> (0 obs : LeafBlockObservations ext) ->
  BlockBefore Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendTransitions past (activationTrace ext)) 4 5 (leaf4Block past ext early4 obs) (leaf5Block past ext early5 obs)
leaf4BeforeLeaf5 past ext early4 early5 obs = MkBlockBefore NoTransitions Refl
