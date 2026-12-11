module DGamma.L2R48GenerationTheory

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
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R33ReachedRegistration
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R38SharedHistory

%default total
%unbound_implicits off


||| Establish the registration tree of a paired full route directly in
||| source mode. All changed segments are checked and child-birth-free;
||| the two removals do not withdraw their earlier physical generations.
export
0 generationTreeAcrossLiveRoutes : {aRoot, bRoot : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 aChildEnd, bChildEnd, aFourEnd, bFourEnd, aEnd, bEnd : SystemState Nat Bool (\key => Unit) Unit String} ->
  (shared : Transitions (siblingState 0) (siblingState 10)) ->
  (orig : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit} (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10)) [1,2]
    [(4, anchorComponent True), (5, anchorComponent False)] aRoot) -> (back : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit} (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10)) [2,1]
    [(4, anchorComponent True), (5, anchorComponent False)] bRoot) ->
  (aChild : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] aRoot aChildEnd) -> (bChild : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] bRoot bChildEnd) ->
  (aFour : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] aChildEnd aFourEnd) -> (bFour : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] bChildEnd bFourEnd) ->
  (aFive : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5] aFourEnd aEnd) -> (bFive : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5] bFourEnd bEnd) ->
  CanonicalRegistrationCorrespondence
    (appendTransitions (appendTransitions (appendTransitions (appendTransitions shared (releaseRouteTrace orig)) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) aChild)) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) aFour)) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) aFive))
    (appendTransitions (appendTransitions (appendTransitions (appendTransitions shared (releaseRouteTrace back)) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) bChild)) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) bFour)) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) bFive)) []
generationTreeAcrossLiveRoutes shared orig back aChild bChild aFour bFour aFive bFive =
  generationHistoryFromFrames shared (afterRoute orig aChild aFour aFive) (afterRoute back bChild bFour bFive)
  where
    0 afterRoute : {0 removed : List Nat} ->
      {rootCut : SystemState Nat Bool (\key => Unit) Unit String} -> {0 childEnd, fourEnd, end : SystemState Nat Bool (\key => Unit) Unit String} ->
      (run : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit} (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10)) removed
        [(4, anchorComponent True), (5, anchorComponent False)] rootCut) ->
      (child : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] rootCut childEnd) -> (four : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] childEnd fourEnd) ->
      (five : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5] fourEnd end) ->
      SharedNoChildFrame shared (appendTransitions (appendTransitions (appendTransitions (appendTransitions shared (releaseRouteTrace run)) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) child)) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) four)) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) five))
    afterRoute run child four five = appendNoChildFrameLife
      (appendNoChildFrameLife (appendNoChildFrameLife
        (MkSharedNoChildFrame (releaseRouteTrace run) Refl (releaseRouteChildFree run)) child) four) five
