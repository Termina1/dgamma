module DGamma.L2R44TripleRun

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import Data.Bool
import Data.Nat
import Data.List.Quantifiers
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R23ChainWord
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R31QuietPrefix
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R41ReleaseScript
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleasePhase
import DGamma.L2R2SmallStates
import DGamma.L2R16AnchorStates
import DGamma.L2R27Native
import DGamma.L2R28InternalSchedules
import DGamma.L2R29LinkedSiblingRun
import DGamma.L2R30ThreeReleased
import DGamma.L2R32RawWhole
import DGamma.L2R32RosterStem
import DGamma.L2R41ReleaseTriple
import DGamma.L2R42NormalWord
import DGamma.L2R42Normalize
import DGamma.L2R44SourceChoice
import DGamma.L2R44CanonicalRun
import DGamma.L2R44CanonicalCompare
import DGamma.L2R44TripleChoice
import DGamma.L2R10OrdinalData

%default total
%unbound_implicits off

||| The real R30 path supplies the left source presentation.
public export
0 r30Presentation : ReadyReleaseSource (fst fixtureDictionaries) (snd fixtureDictionaries) 0 4 (anchorComponent True)
  {ambient = ()} {source = registry (tripleCut 2)} {roots = [(5, anchorComponent False)]}
  {initial = registeredState 0} rawThreeRosterStem [1,2,3] (tripleCut 7)
r30Presentation = MkReadyReleaseSource tripleOriginal originalTripleRoster tripleReleaseSourceValid rawBeforeRosterQuiet

||| R41 already computed the reversed native route and rebuilt roster.
||| This is its actual return, not a reconstruction from the word [3,2,1].
public export
0 r41Presentation : ReadyReleaseSource (fst fixtureDictionaries) (snd fixtureDictionaries) 0 4 (anchorComponent True)
  {ambient = ()} {source = registry (tripleCut 2)} {roots = [(5, anchorComponent False)]}
  {initial = registeredState 0} rawThreeRosterStem [3,2,1] (destination actualTripleReversed)
r41Presentation = MkReadyReleaseSource (reorderedRoute actualTripleReversed) (reorderedRoster actualTripleReversed)
  tripleReleaseSourceValid rawBeforeRosterQuiet

||| Two actual source-driven Maybe invocations, not two supplied
||| anchored result records. R30 and reversed R41 share the real cut.
export
0 tripleCanonicalCalls : CanonicalAgreement r30Presentation r41Presentation
tripleCanonicalCalls = canonicalCallsAgree r30Presentation r41Presentation towardReverse towardOriginal 1 Here tripleTrueOverlap
  where
    0 towardReverse : (actor : Nat) -> (0 present : Elem actor [1,2,3]) -> Elem actor [3,2,1]
    towardReverse _ Here = There (There Here)
    towardReverse _ (There Here) = There Here
    towardReverse _ (There (There Here)) = Here
    towardReverse _ (There (There (There absent))) = absurd absent
    0 towardOriginal : (actor : Nat) -> (0 present : Elem actor [3,2,1]) -> Elem actor [1,2,3]
    towardOriginal _ Here = There (There Here)
    towardOriginal _ (There Here) = There Here
    towardOriginal _ (There (There Here)) = Here
    towardOriginal _ (There (There (There absent))) = absurd absent

||| The left returned full route has its own reached phase at ordinal 13.
export
0 r30CallPhasesAt13 : QuietPrefixReachedPhases Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) [(4, anchorComponent True), (5, anchorComponent False)]
  (canonicalWhole r30Presentation (returnedLeft tripleCanonicalCalls)) 13
r30CallPhasesAt13 = canonicalPhasesAtOriginalCut r30Presentation (returnedLeft tripleCanonicalCalls)

||| The right returned full route has its own reached phase at ordinal 13.
export
0 r41CallPhasesAt13 : QuietPrefixReachedPhases Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) [(4, anchorComponent True), (5, anchorComponent False)]
  (canonicalWhole r41Presentation (returnedRight tripleCanonicalCalls)) 13
r41CallPhasesAt13 = canonicalPhasesAtOriginalCut r41Presentation (returnedRight tripleCanonicalCalls)

||| A second genuine call on the left returned itinerary and rebuilt
||| roster agrees by the scoped observational law, not trace equality.
export
0 tripleSecondCall : (again : CanonicalReleaseReturn (returnedPresentation r30Presentation (returnedLeft tripleCanonicalCalls)) **
  (normalizeCanonicalRelease (returnedPresentation r30Presentation (returnedLeft tripleCanonicalCalls)) = Just again,
   fst (returnedLeft tripleCanonicalCalls) = fst again,
   canonicalWord r30Presentation (returnedLeft tripleCanonicalCalls) =
     canonicalWord (returnedPresentation r30Presentation (returnedLeft tripleCanonicalCalls)) again,
   canonicalSnapshots r30Presentation (returnedLeft tripleCanonicalCalls) =
     canonicalSnapshots (returnedPresentation r30Presentation (returnedLeft tripleCanonicalCalls)) again,
   SameExternalOrchestration (fst fixtureDictionaries) (canonicalWhole r30Presentation (returnedLeft tripleCanonicalCalls))
     (canonicalWhole (returnedPresentation r30Presentation (returnedLeft tripleCanonicalCalls)) again)))
tripleSecondCall = canonicalSecondPass r30Presentation (returnedLeft tripleCanonicalCalls) (exactLeftCall tripleCanonicalCalls)
  1 Here tripleTrueOverlap
