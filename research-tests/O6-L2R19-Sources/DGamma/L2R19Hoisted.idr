module DGamma.L2R19Hoisted

import Builtin
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorTrail
import DGamma.L2R16ProductionBridge
import DGamma.L2R17LexFixture
import DGamma.L2R17LexMeasure
import DGamma.L2R17LexNative
import DGamma.L2R19IndexedCore
import DGamma.L2R19PhaseStructure
import DGamma.L2R2SmallStates
import DGamma.L2R3Attached
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R7CatalogBirth
import DGamma.L2R9OrdinalScan
import DGamma.Metatheory
import Data.Bool
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Data.Vect
import Decidable.Decidable
import Decidable.Equality
import Decidable.Equality.Core
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Num
import Prelude.Types

%default total
%unbound_implicits off

||| Independently inspect the exact indexed frontier and its maximum for
||| ordinal 8: the root4 input precedes the physical Remove2 immediately.
export
0 hoistedAnchorStructuralFacts :
  (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
    (researchAvailability (snd (snd hoistedAnchor))) 8 = Just 7,
   nativeActionAt 5 (fst (snd hoistedAnchor)) = Just (OInsert 4 Root (anchorComponent True)),
   nativeActionAt 6 (fst (snd hoistedAnchor)) = Just (ORemove 2))
hoistedAnchorStructuralFacts = (Refl, Refl, Refl)

||| Structural rejection, not the negation of the PhaseScan Bool. The
||| maximum fixes core end 7. A strictly earlier life forces its start by
||| 5, so the real Root4 at 5 would be inside the actor-only native core.
export
0 hoistedRoot5HasNoStructuralPhase :
  ForcedRootPhase Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (researchAvailability (snd (snd hoistedAnchor))) (MkRootCatalogEntry 8 5 (anchorComponent False)) -> Void
hoistedRoot5HasNoStructuralPhase phase = phasePenultimateRootContradiction phase 5 4 (anchorComponent True)
  (fst hoistedAnchorStructuralFacts) (fst (snd hoistedAnchorStructuralFacts))
