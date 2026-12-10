module DGamma.L2R38IntegrateRoot45

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R5Extensional
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R33ReachedRegistration
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R35HistoryBox
import DGamma.L2R36PlacedPair
import DGamma.L2R38ExactAppend
import DGamma.L2R38ReturnedRoot4At
import DGamma.L2R38Root45Append
import DGamma.L2R38ActualRoot45
import DGamma.L2R38Root45Cells
import DGamma.L2R38PairedRoot45Cells
import DGamma.L2R38FinalEndpoint
import DGamma.L2R38Disciplines
import DGamma.L2R38PairPlacement45
import DGamma.L2R38SupportRoster
import DGamma.L2R38SharedHistory
import DGamma.L2R38GenerationAfter45
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| All retained evidence has these exact two trajectories as indices.
||| The support state is the terminal of the original AB constituent.
public export
record Root45Integration {0 aEnd, bEnd : SystemState Nat Bool (\key => Unit) Unit String}
  (0 original : Transitions (siblingState 0) aEnd) (0 reached : Transitions (siblingState 0) bEnd) where
  constructor MkRoot45Integration
  0 original45Order : LinearizesSupport Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
    (snd fixtureDictionaries) aEnd [0,3,4,5]
  0 extended45History : RoutedHistoryBox (finiteSiblingProtocol [Just True, Just False, Nothing])
    (fst fixtureDictionaries) original reached
  0 full45Placement : CanonicalInputPlacement Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
    (snd fixtureDictionaries) aEnd [0,3,4,5] original reached
  0 extended45Endpoints : RegistryExtensional Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) aEnd bEnd

||| The original stem is consumed on its same actual native path. The
||| reached shared-generation frame is produced by destructing the actual
||| BA release route and checked Child3 life, not supplied by a caller.
export
0 integrateReturned45 : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} ->
  (left : SharedNoChildFrame siblingPrefix original) -> (run : ReturnedRoot4At original) ->
  (step5 : Root5OnStage (root4Appended run)) ->
  Root45Integration
    (appendTransitions (appendTransitions original
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (originalLeaf (root4Appended run))))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (originalLeaf (root5InRoot45 step5))))
    (appendTransitions (appendTransitions (priorReturnedBA run)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root4Appended run))))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root5InRoot45 step5))))
integrateReturned45 left run step5 = case pairedDisciplinesAfter45
    (placedHistories (root4PriorPlacement run)) (root4Appended run) step5 of
  (abLicense, baLicense) => MkRoot45Integration
    (root45Linearizes (afterOriginalLeaf (root5InRoot45 step5)) (originalRoot45Cells run step5))
    (MkRoutedHistoryBox abLicense baLicense
      (generationHistoryAfter45 siblingPrefix left realBA (root4Appended run) step5))
    (returnedPairPlacement45 run step5)
    (root45EndpointRelation (originalRoot45Cells run step5) (reachedRoot45Cells run step5))
  where
    0 realBA : SharedNoChildFrame siblingPrefix (priorReturnedBA run)
    realBA = appendNoChildFrameLife
      (MkSharedNoChildFrame (releaseRouteTrace (routeBAPrior run)) Refl (releaseRouteChildFree (routeBAPrior run)))
      (childBALife run)
