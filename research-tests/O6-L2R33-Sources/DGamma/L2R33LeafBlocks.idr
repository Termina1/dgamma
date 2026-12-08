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
