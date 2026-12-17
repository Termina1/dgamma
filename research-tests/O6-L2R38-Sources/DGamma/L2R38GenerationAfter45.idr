module DGamma.L2R38GenerationAfter45

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R33ReachedRegistration
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R38ExactAppend
import DGamma.L2R38ActualRoot45
import DGamma.L2R38SharedHistory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift the shared-prefix histories through both actual append stages,
||| on each side independently. No assumed new generation map is needed.
export
0 generationHistoryAfter45 :
  {0 sharedCut, aCut, bCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  (shared : Transitions (siblingState 0) sharedCut) ->
  {0 original : Transitions (siblingState 0) aCut} -> {0 reached : Transitions (siblingState 0) bCut} ->
  (left : SharedNoChildFrame shared original) -> (right : SharedNoChildFrame shared reached) ->
  (stage4 : PhysicalLeafAppend 4 original reached) -> (stage5 : Root5OnStage stage4) ->
  CanonicalRegistrationCorrespondence
    (appendTransitions (appendTransitions original
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (originalLeaf stage4)))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (originalLeaf (root5InRoot45 stage5))))
    (appendTransitions (appendTransitions reached
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf stage4)))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root5InRoot45 stage5)))) []
generationHistoryAfter45 shared left right stage4 stage5 = generationHistoryFromFrames shared
  (appendNoChildFrameLife (appendNoChildFrameLife left (originalLeaf stage4)) (originalLeaf (root5InRoot45 stage5)))
  (appendNoChildFrameLife (appendNoChildFrameLife right (reachedLeaf stage4)) (reachedLeaf (root5InRoot45 stage5)))
