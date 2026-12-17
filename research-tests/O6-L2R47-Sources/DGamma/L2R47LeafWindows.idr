module DGamma.L2R47LeafWindows

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.Nat
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R35LeafSuffix
import DGamma.L2R33NativeCoverage
import DGamma.L2R39ReleaseCoverage
import DGamma.L2R39ParentStem
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R45Call
import DGamma.L2R45Survivor
import DGamma.L2R45Roots
import DGamma.L2R33LeafBlocks
import DGamma.L2R27Program
import DGamma.L2R36SiblingCells
import DGamma.L2R38Root4Frame
import DGamma.L2R38Root45Cells
import DGamma.L2R39CellReadback
import DGamma.L2R39RosterActivity
import DGamma.L2R39LeafBlock
import DGamma.L2R47Route

%default total
%unbound_implicits off

||| Child3 stays a child of Parent0 at the actual checked Finish.
export
0 childFinishInstalled : installedAt @{fst fixtureDictionaries} 3 (earlyApplicationFinal canonicalNeutralFinish) = True
childFinishInstalled = snd (activeInstalledAtFromCell (fst fixtureDictionaries) 3 (earlyApplicationFinal canonicalNeutralFinish)
  (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView))
  (finishedChildCell canonicalFinishedCells) Refl)

||| Root4's own checked Finish cell is installed before Root5 begins.
export
0 root4FinishInstalled : installedAt @{fst fixtureDictionaries} 4 (DPair.fst canonicalRoot4Life) = True
root4FinishInstalled = snd (activeInstalledAtFromCell (fst fixtureDictionaries) 4 (DPair.fst canonicalRoot4Life)
  (setFiberLifecycle (freshFiber (anchorComponent True) Root) (Active id EmptyView))
  (root4CheckedActive canonicalRoot4Frame) Refl)

||| A roster member selects a full actual final cell, not a purported
||| consequence of roster membership alone.
export
0 finalRosterActivity : (n : Nat) -> (0 member : Elem n [0,3,4,5]) ->
  (supportedActiveAt @{fst fixtureDictionaries} n (DPair.fst canonicalRoot5Life) = True,
   installedAt @{fst fixtureDictionaries} n (DPair.fst canonicalRoot5Life) = True)
finalRosterActivity n member = root45RosterActivity (DPair.fst canonicalRoot5Life) canonicalRoot45Cells n member

||| Position a terminal singleton on the physical left-associated tape.
||| The empty future is justified structurally, without evaluating past.
public export
0 nativeRoot5Window : {0 first, cut, end : SystemState Nat Bool (\key => Unit) Unit String} ->
  (past : Transitions first cut) ->
  (life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5] cut end) ->
  (0 before : NoLifecycleBy 5 past) -> (0 installed5 : installedAt @{fst fixtureDictionaries} 5 end = True) ->
  (0 active5 : supportedActiveAt @{fst fixtureDictionaries} 5 end = True) ->
  LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 5
    (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))
nativeRoot5Window past life before installed5 active5 = reframePhysicalBlock
  (positionSingletonLeaf (fst fixtureDictionaries) (snd fixtureDictionaries) 5 past life NoTransitions
    before NoLifecycleByEnd installed5 active5)
  (cong (appendTransitions past) (appendEnd (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)))
  where
    0 appendEnd : {0 a, b : SystemState Nat Bool (\key => Unit) Unit String} ->
      (run : Transitions a b) -> appendTransitions run NoTransitions = run
    appendEnd NoTransitions = Refl
    appendEnd (MoreTransitions step rest) = cong (MoreTransitions step) (appendEnd rest)

||| The last window starts after the actual Root4 Finish, not at an
||| expected endpoint. The absence proofs follow the three real pieces.
public export
0 returnedRoot5Window : LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) 5 canonicalRootsTape
returnedRoot5Window = nativeRoot5Window (appendTransitions canonicalChildTape
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (DPair.snd canonicalRoot4Life)))
  (DPair.snd canonicalRoot5Life) noEarly (snd (finalRosterActivity 5 (There (There (There Here)))))
  (fst (finalRosterActivity 5 (There (There (There Here)))))
  where
    0 distinct0 : Not (the Nat 5 = 0)
    distinct0 Refl impossible
    0 distinct3 : Not (the Nat 5 = 3)
    distinct3 Refl impossible
    0 distinct4 : Not (the Nat 5 = 4)
    distinct4 Refl impossible
    0 noEarly : NoLifecycleBy 5 (appendTransitions canonicalChildTape
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (DPair.snd canonicalRoot4Life)))
    noEarly = appendNoActorLife (appendNoActorLife (noEarlyOnReturnedRoute 5 distinct0)
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (noActorInOnly distinct3) canonicalNeutralLife))
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (noActorInOnly distinct4) (DPair.snd canonicalRoot4Life))

||| Position the penultimate singleton. Its future is exactly the
||| next checked life, not a proof-irrelevant ordering label.
public export
0 nativeRoot4Window : {0 first, cut, finished, end : SystemState Nat Bool (\key => Unit) Unit String} ->
  (past : Transitions first cut) ->
  (life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] cut finished) ->
  (later : Transitions finished end) ->
  (0 before : NoLifecycleBy 4 past) -> (0 after : NoLifecycleBy 4 later) ->
  (0 installed4 : installedAt @{fst fixtureDictionaries} 4 finished = True) ->
  (0 active4 : supportedActiveAt @{fst fixtureDictionaries} 4 end = True) ->
  LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 4
    (appendTransitions (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)) later)
nativeRoot4Window past life later before after installed4 active4 = reframePhysicalBlock
  (positionSingletonLeaf (fst fixtureDictionaries) (snd fixtureDictionaries) 4 past life later before after installed4 active4)
  (sym (appendTransitionsAssociative past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life) later))

||| On the real return, Root4's own Finish supplies installedness; the
||| checked future contains only Root5's life.
public export
0 returnedRoot4Window : LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) 4 canonicalRootsTape
returnedRoot4Window = nativeRoot4Window canonicalChildTape (DPair.snd canonicalRoot4Life)
  (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (DPair.snd canonicalRoot5Life))
  prior later root4FinishInstalled (fst (finalRosterActivity 4 (There (There Here))))
  where
    0 distinct0 : Not (the Nat 4 = 0)
    distinct0 Refl impossible
    0 distinct3 : Not (the Nat 4 = 3)
    distinct3 Refl impossible
    0 distinct5 : Not (the Nat 4 = 5)
    distinct5 Refl impossible
    0 prior : NoLifecycleBy 4 canonicalChildTape
    prior = appendNoActorLife (noEarlyOnReturnedRoute 4 distinct0)
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 4 (noActorInOnly distinct3) canonicalNeutralLife)
    0 later : NoLifecycleBy 4 (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (DPair.snd canonicalRoot5Life))
    later = noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 4 (noActorInOnly distinct5) (DPair.snd canonicalRoot5Life)

||| Position Child3 with two independent native suffixes to its right.
||| Reassociation only changes the physical decomposition equation.
public export
0 nativeChild3Window : {0 first, cut, finished, middle, end : SystemState Nat Bool (\key => Unit) Unit String} ->
  (past : Transitions first cut) ->
  (life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] cut finished) ->
  (firstTail : Transitions finished middle) -> (lastTail : Transitions middle end) ->
  (0 before : NoLifecycleBy 3 past) -> (0 after : NoLifecycleBy 3 (appendTransitions firstTail lastTail)) ->
  (0 installed3 : installedAt @{fst fixtureDictionaries} 3 finished = True) ->
  (0 active3 : supportedActiveAt @{fst fixtureDictionaries} 3 end = True) ->
  LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 3
    (appendTransitions (appendTransitions (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)) firstTail) lastTail)
nativeChild3Window past life firstTail lastTail before after installed3 active3 = reframePhysicalBlock
  (positionSingletonLeaf (fst fixtureDictionaries) (snd fixtureDictionaries) 3 past life
    (appendTransitions firstTail lastTail) before after installed3 active3)
  (sym (trans (appendTransitionsAssociative (appendTransitions past
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)) firstTail lastTail)
    (appendTransitionsAssociative past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)
      (appendTransitions firstTail lastTail))))

||| The retained independent ChildOf 0 is located after the returned
||| release/root insertion route. Its own native life is not a root life.
public export
0 returnedChild3Window : LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) 3 canonicalRootsTape
returnedChild3Window = nativeChild3Window (appendTransitions siblingPrefix (releaseRouteTrace siblingBARoute))
  canonicalNeutralLife tail4 tail5 (noEarlyOnReturnedRoute 3 distinct0) later childFinishInstalled
  (fst (finalRosterActivity 3 (There Here)))
  where
    0 distinct0 : Not (the Nat 3 = 0)
    distinct0 Refl impossible
    0 distinct4 : Not (the Nat 3 = 4)
    distinct4 Refl impossible
    0 distinct5 : Not (the Nat 3 = 5)
    distinct5 Refl impossible
    0 tail4 : Transitions (earlyApplicationFinal canonicalNeutralFinish) (DPair.fst canonicalRoot4Life)
    tail4 = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (DPair.snd canonicalRoot4Life)
    0 tail5 : Transitions (DPair.fst canonicalRoot4Life) (DPair.fst canonicalRoot5Life)
    tail5 = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (DPair.snd canonicalRoot5Life)
    0 later : NoLifecycleBy 3 (appendTransitions tail4 tail5)
    later = appendNoActorLife
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 3 (noActorInOnly distinct4) (DPair.snd canonicalRoot4Life))
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 3 (noActorInOnly distinct5) (DPair.snd canonicalRoot5Life))
