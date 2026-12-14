module DGamma.CP5L3R8A9AfterGenerationBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5RetirementHistorySpike
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The current-generation stamp of any actual A9 control lies strictly
||| before that control's physical site, on the very prefix that A9 scans.
export
0 l3r8A9AfterGenerationBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {initial, finalState : SystemState name key value world error} ->
  {tape : Transitions initial finalState} ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq tape) ->
  LT (generationBirthOrdinal (generatedCurrent packet)) (locatedActionOrdinal (generatedOccurrence packet))
l3r8A9AfterGenerationBirth {name} {key} {world} {error} {value} nameEq packet =
  order (currentBirthFromGenerationScan name key world error value nameEq
    (beforeActionOccurrence (generatedOccurrence packet)) (generatedScanOrdinal packet)
    (generatedLive packet) (generatedScan packet) (generatedActor packet) (generatedCurrent packet) (generatedCurrentExact packet))
  where
    0 order : CurrentGenerationBirth name key world error value (beforeActionOccurrence (generatedOccurrence packet))
      (generatedActor packet) (generatedCurrent packet) ->
      LT (generationBirthOrdinal (generatedCurrent packet)) (locatedActionOrdinal (generatedOccurrence packet))
    order (MkCurrentGenerationBirth parent component birth stamp) =
      replace {p = \earlier => LT earlier (locatedActionOrdinal (generatedOccurrence packet))}
        (sym (cong generationBirthOrdinal stamp))
        (observedActionPositionBound name key world error value (beforeActionOccurrence (generatedOccurrence packet))
          (locatedActionOrdinal birth) (OInsert (generatedActor packet) parent component)
          (rawClosingActionAtLocated name key world error value (beforeActionOccurrence (generatedOccurrence packet))
            (OInsert (generatedActor packet) parent component) birth))
