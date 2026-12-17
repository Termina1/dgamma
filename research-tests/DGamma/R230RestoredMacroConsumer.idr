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

||| Both typed birth directions of the exact restored call. Both stamps
||| and tags refer to the authentic operational occurrences returned here.
export
0 restoredMacroRootRoundTrip :
  (finalState : SystemState Nat R45Key R45Value Unit String **
    reached : Transitions (restoredIndependentState 0) finalState **
    rho : NameBijection Nat ** pi : NameBijection Nat **
    arrived : LocatedActionOccurrence (OInsert (renameForward rho 0) Root r45Child) reached **
    returned : LocatedActionOccurrence (OInsert (renameBackward rho (renameForward rho 0)) Root r45Child)
      (restoredIndependentTrace False) **
    (generationForward (macroGenerationMap rho pi) (locatedRegistrationGeneration restoredMacroRootZero) =
       locatedRegistrationGeneration arrived,
     generationBackward (macroGenerationMap rho pi) (locatedRegistrationGeneration arrived) =
       locatedRegistrationGeneration returned,
     transitionTag (locatedTransition arrived) = transitionTag (locatedTransition restoredMacroRootZero),
     transitionTag (locatedTransition returned) = transitionTag (locatedTransition arrived)))
restoredMacroRootRoundTrip = consume restoredMacroRootZero restoredRenamedMacro
  where
    0 consume : (sourceBirth : LocatedActionOccurrence (OInsert 0 Root r45Child) (restoredIndependentTrace False)) ->
      legacyNominalMacroResult r45NameEq r45KeyEq r45Protocol restoredSwapZeroOne
        (restoredIndependentTrace False) restoredIndependentDecomposition
        restoredIndependentBundle restoredIndependentSafety ->
      (finalState : SystemState Nat R45Key R45Value Unit String **
        reached : Transitions (restoredIndependentState 0) finalState **
        rho : NameBijection Nat ** pi : NameBijection Nat **
        arrived : LocatedActionOccurrence (OInsert (renameForward rho 0) Root r45Child) reached **
        returned : LocatedActionOccurrence (OInsert (renameBackward rho (renameForward rho 0)) Root r45Child)
          (restoredIndependentTrace False) **
        (generationForward (macroGenerationMap rho pi) (locatedRegistrationGeneration sourceBirth) =
           locatedRegistrationGeneration arrived,
         generationBackward (macroGenerationMap rho pi) (locatedRegistrationGeneration arrived) =
           locatedRegistrationGeneration returned,
         transitionTag (locatedTransition arrived) = transitionTag (locatedTransition sourceBirth),
         transitionTag (locatedTransition returned) = transitionTag (locatedTransition arrived)))
    consume sourceBirth (finalState ** reached ** windows ** rightMember ** leftMember ** rho ** pi **
      (premises, kernel, layout, fixedInitial, support, fixSource, fixReached)) =
        case macroForwardBirth {name = Nat} {key = R45Key} {world = Unit} {error = String} {value = R45Value}
          {left = restoredIndependentTrace False} {right = reached} rho pi (macroEdgeOccurrences kernel)
          {n = 0} {parent = Root} {c = r45Child} sourceBirth of
            (arrived ** (_, arrivedTag, forwardStamp)) =>
              case macroBackwardBirth {name = Nat} {key = R45Key} {world = Unit} {error = String} {value = R45Value}
                {left = restoredIndependentTrace False} {right = reached} rho pi (macroEdgeOccurrences kernel)
                {n = renameForward rho 0} {parent = Root} {c = r45Child} arrived of
                  (returned ** (_, returnedTag, backwardStamp)) =>
                    (finalState ** reached ** rho ** pi ** arrived ** returned **
                      (forwardStamp, backwardStamp, arrivedTag, returnedTag))

||| Read the right Begin from the selected reached window, where the layout
||| puts it at cut two; the original window opens at cut four. Its occurrence
||| is built from the returned dependent decomposition, not an action search.
export
0 restoredMacroNativeRightOpening :
  (finalState : SystemState Nat R45Key R45Value Unit String **
    reached : Transitions (restoredIndependentState 0) finalState **
    opening : LocatedActionOccurrence (LBegin 1) reached **
    (locatedActionOrdinal opening = 2,
     transitionTag (locatedTransition opening) = LBeginTag,
     transitionCount (traceBeforeBlock (restoredIndependentBlocks 1 (There Here))) = 4))
restoredMacroNativeRightOpening = consume restoredRenamedMacro
  where
    0 consume : legacyNominalMacroResult r45NameEq r45KeyEq r45Protocol restoredSwapZeroOne
      (restoredIndependentTrace False) restoredIndependentDecomposition
      restoredIndependentBundle restoredIndependentSafety ->
      (finalState : SystemState Nat R45Key R45Value Unit String **
        reached : Transitions (restoredIndependentState 0) finalState **
        opening : LocatedActionOccurrence (LBegin 1) reached **
        (locatedActionOrdinal opening = 2,
         transitionTag (locatedTransition opening) = LBeginTag,
         transitionCount (traceBeforeBlock (restoredIndependentBlocks 1 (There Here))) = 4))
    consume (finalState ** reached ** windows ** rightMember ** leftMember ** rho ** pi **
      (_, _, layout, _, _, _, _)) =
        attach reached (decomposedBlock windows 1 rightMember) (sym (equalPrefixLength layout))
      where
        0 attach : {end : SystemState Nat R45Key R45Value Unit String} ->
          (actual : Transitions (restoredIndependentState 0) end) ->
          (window : LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq 1 actual) ->
          transitionCount (traceBeforeBlock window) = 2 ->
          (finalState : SystemState Nat R45Key R45Value Unit String **
            reached : Transitions (restoredIndependentState 0) finalState **
            opening : LocatedActionOccurrence (LBegin 1) reached **
            (locatedActionOrdinal opening = 2,
             transitionTag (locatedTransition opening) = LBeginTag,
             transitionCount (traceBeforeBlock (restoredIndependentBlocks 1 (There Here))) = 4))
        attach {end} actual window exact =
          (end ** actual ** MkLocatedActionOccurrence (blockPreStart window) (blockStart window)
            (traceBeforeBlock window) (beginTransition (blockOpening window))
            (appendTransitions (blockBody window) (traceAfterBlock window)) Refl (blockDecomposition window) **
            (exact, Refl, Refl))
