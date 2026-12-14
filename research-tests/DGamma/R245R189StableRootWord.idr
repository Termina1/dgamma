module DGamma.R245R189StableRootWord

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19StableRootsSpike
import DGamma.CP5O19StableCrossTraceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R228R189LegacyTwin
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Native input readback on the supported R189 twin's ACTUAL output.
||| The exact two root requests follow from its sealed external relation
||| and the original six-edge tape, not from either guessed target trace.
public export
0 r245R189StableRootWord :
  DPair.fst (nativeStableRootTape r45NameEq (restoredIndependentState 0) (blockSwapTrace restoredR189Supported)) =
    [OInsert 0 Root r45Child, OInsert 1 Root r45Child]
r245R189StableRootWord = sym (sameNativeRootWord (blockSwapSameExternalInputs restoredR189Supported)
  sourceTape (DPair.snd (nativeStableRootTape r45NameEq (restoredIndependentState 0) (blockSwapTrace restoredR189Supported))))
  where
    0 noRoot : {before, afterState : SystemState Nat R45Key R45Value Unit String} -> (edge : Transition before afterState) ->
      isLifecycleAction (transitionAction edge) = True -> Not (RootOrchestrationStep r45NameEq edge)
    noRoot edge life (RootInsertStep request) = case trans (sym (cong isLifecycleAction request)) life of Refl impossible
    noRoot edge life (RootRetireStep _ _ _ request) = case trans (sym (cong isLifecycleAction request)) life of Refl impossible
    noRoot edge life (RootRemoveStep _ _ _ request) = case trans (sym (cong isLifecycleAction request)) life of Refl impossible

    0 sourceTape : StableRootTape r45NameEq (restoredIndependentTrace False) [OInsert 0 Root r45Child, OInsert 1 Root r45Child]
    sourceTape = TapeExternal _ _ (RootInsertStep Refl)
      (TapeExternal _ _ (RootInsertStep Refl)
        (TapeInternal _ _ (noRoot _ Refl)
          (TapeInternal _ _ (noRoot _ Refl)
            (TapeInternal _ _ (noRoot _ Refl)
              (TapeInternal _ _ (noRoot _ Refl) TapeEnd)))))
