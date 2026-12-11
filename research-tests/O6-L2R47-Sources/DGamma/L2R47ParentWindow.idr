module DGamma.L2R47ParentWindow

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
import DGamma.L2R30LeafFrames
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R30SourceReleaseTail
import DGamma.L2R34Schedule
import DGamma.L2R39CellReadback
import DGamma.L2R39RosterActivity
import DGamma.L2R39LeafBlock
import DGamma.L2R39ExtendedWindow
import DGamma.L2R47Route

%default total
%unbound_implicits off

||| The source-derived full Parent0 cell at the actual R44 destination
||| establishes activity before the independent Child3 life starts.
export
0 parentActiveOnReturn : supportedActiveAt @{fst fixtureDictionaries} 0 (canonicalDestination siblingReadySource siblingReturned) = True
parentActiveOnReturn = fst (activeInstalledAtFromCell (fst fixtureDictionaries) 0
  (canonicalDestination siblingReadySource siblingReturned) (siblingFrame 3) parentZeroAtReturn Refl)

||| Produce the attached production block from a physical [2,1] route
||| and the original checked owner stem. The attached child is 1, whose
||| True key is also read by Root4; Root5 is in the ordered root tail.
public export
0 attachParentOnRoute : {0 cut : SystemState Nat Bool (\key => Unit) Unit String} ->
  (run : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] cut) ->
  (0 active : supportedActiveAt @{fst fixtureDictionaries} 0 cut = True) ->
  RootTailAttachment Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0
    (appendTransitions siblingPrefix (releaseRouteTrace run))
attachParentOnRoute run active = replace {p = \past =>
    RootTailAttachment Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0
      (appendTransitions past (releaseRouteTrace run))} parentStemAsPrefix
  (attachRoutedLastLeaf (fst fixtureDictionaries) (snd fixtureDictionaries)
    0 1 4 (anchorComponent True) () (registry (siblingState 10)) [2] siblingParentStem
    readyA (snd siblingRoster) distinct True Here Here run active)
  where
    0 readyA : ReadyLeaf Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) 0 1 (registry (siblingState 10))
    readyA = MkReadyLeaf (retireFiber (freshFiber (anchorComponent True) (ChildOf 0))) Refl Refl Refl Refl Refl
    0 distinct : Not (Elem (the Nat 1) [2])
    distinct Here impossible
    distinct (There beyond) = absurd beyond

||| The owned release and ordered forced root bundle are produced on
||| the R44-returned route itself, not reconstructed from a BA equality.
public export
0 parentOnReturnedBase : RootTailAttachment Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (appendTransitions siblingPrefix (releaseRouteTrace siblingBARoute))
parentOnReturnedBase = attachParentOnRoute siblingBARoute parentActiveOnReturn

||| Extend just the post-window of an already attached parent by the
||| real three foreign lives. Preserve the past, opening and body.
public export
0 nativeParentExtension : {0 first, cut, finished3, finished4, end : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 past : Transitions first cut} ->
  (old : LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 past) ->
  (tail3 : Transitions cut finished3) -> (tail4 : Transitions finished3 finished4) -> (tail5 : Transitions finished4 end) ->
  (0 absent : NoLifecycleBy 0 (appendTransitions tail3 (appendTransitions tail4 tail5))) ->
  (0 active : supportedActiveAt @{fst fixtureDictionaries} 0 end = True) ->
  LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0
    (appendTransitions (appendTransitions (appendTransitions past tail3) tail4) tail5)
nativeParentExtension {past} old tail3 tail4 tail5 absent active =
  extendLocatedWindow old (appendTransitions tail3 (appendTransitions tail4 tail5))
    (sym (trans (appendTransitionsAssociative (appendTransitions past tail3) tail4 tail5)
      (appendTransitionsAssociative past tail3 (appendTransitions tail4 tail5)))) absent active

||| The owned parent body stays separate from the independent Child3
||| life; all three foreign lifetimes are in its post-window.
public export
0 returnedParentWindow : LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) 0 canonicalRootsTape
returnedParentWindow = nativeParentExtension (productionTailBlock parentOnReturnedBase)
  (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) canonicalNeutralLife)
  (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (DPair.snd canonicalRoot4Life))
  (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (DPair.snd canonicalRoot5Life))
  (appendNoActorLife
    (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (noActorInOnly apart3) canonicalNeutralLife)
    (appendNoActorLife
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (noActorInOnly apart4) (DPair.snd canonicalRoot4Life))
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (noActorInOnly apart5) (DPair.snd canonicalRoot5Life))))
  (fst (root45RosterActivity (DPair.fst canonicalRoot5Life) canonicalRoot45Cells 0 Here))
  where
    0 apart3 : Not (the Nat 0 = 3)
    apart3 Refl impossible
    0 apart4 : Not (the Nat 0 = 4)
    apart4 Refl impossible
    0 apart5 : Not (the Nat 0 = 5)
    apart5 Refl impossible
