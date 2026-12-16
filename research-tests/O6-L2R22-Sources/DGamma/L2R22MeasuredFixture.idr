module DGamma.L2R22MeasuredFixture

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R6IterationObligations
import DGamma.L2R8NativeWords
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R17LexMeasure
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireSquare
import DGamma.L2R21Episode
import DGamma.L2R21Group
import DGamma.L2R21GroupFixture
import DGamma.L2R21GroupReached
import DGamma.L2R21GroupTerminal
import DGamma.L2R22GroupMoves
import DGamma.L2R22PhaseResult
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Data.Vect
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Use the established genuine generated-child source. No copied source
||| snapshots, supplied squares or claimed terminal distances enter here.
public export
0 measuredGeneratedGroup :
  (normal : GroupNormalization Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    4 5 0 (anchorComponent True) (anchorComponent False) 2 groupBase (gRoot4 groupFixtureChecks) groupSourceTrail **
   GroupDistanceIteration Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    4 5 0 (anchorComponent True) (anchorComponent False) 2 normal)
measuredGeneratedGroup = constructMeasuredGroup (fst fixtureDictionaries) (snd fixtureDictionaries) 4 5 0
  (anchorComponent True) (anchorComponent False) groupBase groupReady groupNoSecondRelease
  (gRoot4 groupFixtureChecks) (snd groupSourceRun) (gRoot5 groupFixtureChecks) (RetireEmpty (groupState 9))

||| Exercise the unchanged old result AND actual PlacedBundle together.
public export
0 generatedPlacedPhaseResult :
  (phase : PhaseIterationResult Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) groupSourceTrail **
   PlacedBundle Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (iterationTrail phase) 5)
generatedPlacedPhaseResult =
  measuredPlacedPhaseResult groupReleaseEpisode groupBase groupReady groupNoSecondRelease
    (fst measuredGeneratedGroup) (snd measuredGeneratedGroup) Refl

||| Observe whole source and terminal coordinates on both actual catalogs.
||| Keep the reached normalization under its dependent binder rather than
||| reducing a closed two-passage replay during elaboration.
public export
0 generatedDistanceRegression :
  (normal : GroupNormalization Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    4 5 0 (anchorComponent True) (anchorComponent False) 2 groupBase (gRoot4 groupFixtureChecks) groupSourceTrail **
   (checked : GroupDistanceIteration Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      4 5 0 (anchorComponent True) (anchorComponent False) 2 normal **
    (toList (externalRootMeasure (fst fixtureDictionaries) (snd fixtureDictionaries) groupSourceTrail) = [0, 2],
     map (\entry => rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (normalizedGroupTrail normal) (catalogOrdinal entry))
       (scanRootCatalog 0 (normalizedGroupTrail normal)) = [0, 0],
     admittedIterationLength (measuredIteration checked) = 2)))
generatedDistanceRegression = case measuredGeneratedGroup of
  (normal ** checked) => (normal ** checked **
    (snd (snd (snd groupSourceMeasure)), measuredGroupEndCoordinates groupBase groupReady groupNoSecondRelease normal checked,
     measuredLength checked))
