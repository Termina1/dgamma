module DGamma.R230RestoredMacroConsumer

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.R222MacroAdjacentLayout
import DGamma.R222MacroEndpoint
import DGamma.R222MacroOccurrence
import DGamma.R224LegacySyntax
import DGamma.R227EmptyRootSyntax
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R228R189LegacyTwin
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R230LegacyNominalProducer
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Recognize the original two source blocks, not the reached windows.
export
0 restoredMacroRecognition : (actor : Nat) -> (member : Elem actor [0, 1]) ->
  legacyEmptyWrapperSyntax (blockActorOnly (decomposedBlock restoredIndependentDecomposition actor member)) = True
restoredMacroRecognition Z member = Refl
restoredMacroRecognition (S Z) member = Refl
restoredMacroRecognition (S (S later)) member = case member of
  Here impossible
  There Here impossible
  There (There absent) => case absent of Here impossible; There rest impossible

||| The original restored R189 source now calls the nominal macro twin.
export
0 restoredRenamedMacro :
  legacyNominalMacroResult r45NameEq r45KeyEq r45Protocol restoredSwapZeroOne
    (restoredIndependentTrace False) restoredIndependentDecomposition
    restoredIndependentBundle restoredIndependentSafety
restoredRenamedMacro = legacyRenamedMacroSourceProducer r45NameEq r45KeyEq r45Protocol restoredSwapZeroOne
  (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle
  restoredIndependentUnique restoredIndependentSafety restoredMacroRecognition

||| The occurrence is attached to the actual six-edge source by decomposition.
export
0 restoredMacroRootZero :
  LocatedActionOccurrence (OInsert 0 Root r45Child) (restoredIndependentTrace False)
restoredMacroRootZero = MkLocatedActionOccurrence
  (restoredIndependentState 0) (restoredIndependentState 1) NoTransitions
  (Fired r45NameEq r45KeyEq (OInsert 0 Root r45Child) OInsertTag Refl)
  (MoreTransitions (Fired r45NameEq r45KeyEq (OInsert 1 Root r45Child) OInsertTag Refl)
    (MoreTransitions (beginTransition (blockOpening (restoredIndependentBlocks 0 Here)))
      (appendTransitions (blockBody (restoredIndependentBlocks 0 Here))
        (traceAfterBlock (restoredIndependentBlocks 0 Here))))) Refl Refl
