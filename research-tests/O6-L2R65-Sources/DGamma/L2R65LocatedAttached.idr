module DGamma.L2R65LocatedAttached

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R41ReleasePhase
import DGamma.L2R53Publisher
import DGamma.L2R60NativeRemovalPrefix
import DGamma.L2R64FalseObserver
import DGamma.L2R65YieldingOwner
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65ChildReleaseLead
import DGamma.L2R65RootEightTape
import DGamma.L2R65RootEightBundle
import DGamma.L2R65FreshActorCore
import DGamma.L2R65FreshInstalledBody
import DGamma.L2R65AttachedBodyTape

%default total
%unbound_implicits off

||| Produce a production located block on the literal tape ending at the
||| attached Root8 birth. A nonempty earlier history must supply its own
||| no-earlier-owner-lifecycle proof (the empty local prefix needs none).
public export
0 freshLocatedAttached : {start, first : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  (prior : Transitions first (ownerBorn (arrival episode))) -> (0 quiet : NoLifecycleBy 6 prior) ->
  (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag) ->
  LocatedOpenEpisodeBlock Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 6
    (appendTransitions prior (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LBegin 6) LBeginTag (earlyApplicationChecked (opening episode)))
      (appendTransitions (attachedBodyTape episode born) NoTransitions)))
freshLocatedAttached episode prior quiet born = MkLocatedOpenEpisodeBlock
  (ownerBorn (arrival episode)) (earlyApplicationFinal (opening episode)) (earlyApplicationFinal born)
  prior (MkBeginStep (earlyApplicationChecked (opening episode))) (attachedBodyTape episode born)
  (freshInstalledBody episode born)
  (ActorWithForcedRoots (appendTransitions (childReleaseLead episode) (nativeRemovalPrefix (childRoute (released episode))))
    (freshActorCore episode) (rootEightTape born) (rootEightBundle episode born))
  NoTransitions quiet NoLifecycleByEnd active Refl
  where
    0 distinct : Not (the Nat 6 = 8)
    distinct Refl impossible

    afterRemove : SystemState Nat Bool (\_ => Unit) Unit String
    afterRemove = MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode)))

    0 ownerFound : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
      @{fst fixtureDictionaries} 6 (registry (earlyApplicationFinal born)) = Just (activeOwnerRow (finish episode))
    ownerFound = trans (systemLocalUpdateForeign (fst fixtureDictionaries) 6 8 distinct afterRemove (earlyApplicationFinal born)
      (applyActionLocalUpdate (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 8 Root (publishingRoot True))
        afterRemove (earlyApplicationFinal born) OInsertTag (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
          (OInsert 8 Root (publishingRoot True)) afterRemove (earlyApplicationFinal born) OInsertTag (earlyApplicationChecked born))))
      (activeOwnerRetained (released episode))

    0 active : supportedActiveAt @{fst fixtureDictionaries} 6 (earlyApplicationFinal born) = True
    active = rewrite ownerFound in ownerIsActive (finish episode)
