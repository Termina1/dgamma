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
