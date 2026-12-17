module DGamma.L2R45Source

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.Nat
import Data.Fin
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R23ChainWord
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R31QuietPrefix
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R41ReleaseScript
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleasePhase
import DGamma.L2R42Distinct
import DGamma.L2R42NormalWord
import DGamma.L2R42Anchor
import DGamma.L2R42Normalize
import DGamma.L2R42NormalLaws
import DGamma.L2R44Priority
import DGamma.L2R44SourceChoice
import DGamma.L2R44CanonicalRun
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.CP4DeletionReadiness
import DGamma.L2R34Schedule
import DGamma.L2R39ParentStem

%default total
%unbound_implicits off

||| Both released children are read at the R34 second-retirement cut.
||| Child3 is installed there but does not belong to this removal roster.
export
0 siblingReadyRoster : LeafRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
  (fst fixtureDictionaries) 0 (registry (siblingState 10)) [1,2]
siblingReadyRoster = LeafRosterMore (fst siblingRoster) (\present => case present of
  Here impossible
  There absent => absurd absent) (snd siblingRoster)

||| The literal R39 owner stem is the R34 prefix, including all three
||| real yields and the two Retires. It contains no Remove.
export
0 siblingStemBeforeRemoval : All (\action => nonRemoveLabel action = True)
  (chainWord (ownerRosterTape siblingParentStem))
siblingStemBeforeRemoval = rewrite parentStemAsPrefix in
  (Refl :: Refl :: Refl :: Refl :: Refl :: Refl :: Refl :: Refl :: Refl :: Refl :: [])

||| The source-driven normalizer's sole input is the authentic [1,2]
||| R34 trajectory, live readiness and common physical owner stem.
public export
0 siblingReadySource : ReadyReleaseSource (fst fixtureDictionaries) (snd fixtureDictionaries) 0 4 (anchorComponent True)
  {ambient = ()} {source = registry (siblingState 10)} {roots = [(5, anchorComponent False)]}
  {initial = siblingState 0} siblingParentStem [1,2] (siblingState 14)
siblingReadySource = MkReadyReleaseSource siblingOriginalRoute siblingReadyRoster
  (checkedTransitionTargetValid (siblingEdge 9)) siblingStemBeforeRemoval

||| The real source binding of retired Child1 supplies True to Root4.
||| This is evidence of overlap, not a demanded solver choice.
export
0 siblingTrueOverlap : SourceOverlap (fst fixtureDictionaries) (registry (siblingState 10)) (anchorComponent True) 1
siblingTrueOverlap = MkSourceOverlap True (retireFiber (freshFiber (anchorComponent True) (ChildOf 0))) Refl Here Here

||| Read back the executable selector on the actual R34 ready registry.
export
0 siblingSelectionObserved : map (\(Element (actor ** hit) _) => (actor, sharedKey hit))
  (chooseReleaseAnchor (fst fixtureDictionaries) (snd fixtureDictionaries)
    (registry (siblingState 10)) (anchorComponent True) [1,2]) = Just (the Nat 1, True)
siblingSelectionObserved = Refl
