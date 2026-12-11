module DGamma.L2R47Histories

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
import DGamma.L2R34Release
import DGamma.L2R33ReachedRegistration
import DGamma.L2R35ObservedOpening
import DGamma.L2R35OriginalNeutralPair
import DGamma.L2R35HistoryBox
import DGamma.L2R38SharedHistory
import DGamma.L2R38Disciplines
import DGamma.L2R47Original

%default total
%unbound_implicits off

||| Extend discipline without hypothesizing absence of recovery on the
||| original tape; the appended checked Finish spines supply that fact.
export
0 extendActualDiscipline : {0 first, cut, mid, end : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 earlier : Transitions first cut} ->
  (0 before : RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries) earlier) ->
  (four : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] cut mid) ->
  (five : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5] mid end) ->
  RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries)
    (appendTransitions (appendTransitions earlier (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) four))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) five))
extendActualDiscipline before four five = disciplineAfterCheckedLeaf (finiteSiblingProtocol [Just True, Just False, Nothing])
  (fst fixtureDictionaries) (snd fixtureDictionaries)
  (disciplineAfterCheckedLeaf (finiteSiblingProtocol [Just True, Just False, Nothing])
    (fst fixtureDictionaries) (snd fixtureDictionaries) before four) five

||| The original license is extended only by its native lifecycle.
export
0 originalRootsLicensed : RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing])
  (fst fixtureDictionaries) originalRootsTape
originalRootsLicensed = extendActualDiscipline {earlier = originalChildTape} (originalDiscipline canonicalChildHistories)
  (DPair.snd originalRoot4Life) (DPair.snd originalRoot5Life)

||| The actual returned license is extended by the right-hand lives,
||| not by either of the original-side applications.
export
0 returnedRootsLicensed : RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing])
  (fst fixtureDictionaries) canonicalRootsTape
returnedRootsLicensed = extendActualDiscipline {earlier = canonicalChildTape} (actualDiscipline canonicalChildHistories)
  (DPair.snd canonicalRoot4Life) (DPair.snd canonicalRoot5Life)
