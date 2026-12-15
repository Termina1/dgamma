module DGamma.R250ReachedReplayBundle

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4Support
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Metatheory
import DGamma.Unified
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182Capital
import DGamma.R250ReachedRankCapital
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Assemble replay capital over any reached R45 trace with its own
||| discipline and terminal quietness, failure freedom and support agreement.
||| No endpoint shape, order word, registration count or fixture is fixed.
public export
0 r250ReachedReplayBundle :
  {final : SystemState Nat R45Key R45Value Unit String} ->
  (reached : ReachedFromEmpty Nat R45Key Unit String R45Value r45NameEq r45KeyEq final) ->
  RegistrationDiscipline r45Protocol r45NameEq (reachTrace reached) ->
  quiet @{r45NameEq} @{r45KeyEq} final = True -> noFailedFibers final = True ->
  SupportMatchesActive r45NameEq r45KeyEq final ->
  ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq (reachTrace reached)
r250ReachedReplayBundle reached discipline quietFinal noFailed support =
  case r250ReachedRankCapital reached discipline of
    (provenance, ranked, parentRanks, precedence, combined) =>
      MkReplayInvariantBundle (reachAligned reached) discipline
        (reachInitialWellFormed reached) (reachInitialEmpty reached)
        (alignedTraceWellFormedEnd r45NameEq r45KeyEq (reachTrace reached) (reachAligned reached)
          (reachInitialWellFormed reached)) quietFinal noFailed (totalSteps (reachTrace reached))
        (MkTraceIndependent
          (\left, right, distinct, leftT, rightT, origin => restoredCommuteAt
            (runTraceEffectTransformation leftT) (runTraceEffectTransformation rightT)
            (restoredTransformationRespects left leftT) (restoredTransformationRespects right rightT)
            origin (runTraceEffectTransformation leftT origin) (runTraceEffectTransformation rightT origin) Refl Refl)
          (\left, right, distinct, stage, foreign, origin => restoredIteratorObserved
            left stage (runTraceEffectTransformation foreign) origin (runTraceEffectTransformation foreign origin) Refl))
        provenance ranked parentRanks precedence combined support
  where
    0 totalSteps : {first, final : SystemState Nat R45Key R45Value Unit String} ->
      (trace : Transitions first final) -> TraceComponentsTotal r45NameEq r45KeyEq trace
    totalSteps NoTransitions = TraceComponentsTotalEnd
    totalSteps (MoreTransitions edge rest) =
      TraceComponentsTotalStep edge rest (\fiber, found, active, key, required => case key of _ impossible)
        (totalSteps rest)
