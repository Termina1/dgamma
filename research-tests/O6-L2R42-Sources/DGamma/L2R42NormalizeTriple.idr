module DGamma.L2R42NormalizeTriple

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.Interfaces
import Prelude.EqOrd
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R5Extensional
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R18HistoryCut
import DGamma.L2R21Episode
import DGamma.L2R23ChainWord
import DGamma.L2R26WordBirth
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R28InternalSchedules
import DGamma.L2R29LinkedSiblingRun
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R30ThreeReleased
import DGamma.L2R31QuietPrefix
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R32RawWhole
import DGamma.L2R32RosterStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleaseTriple
import DGamma.L2R42Synthesis
import DGamma.L2R42NormalWord
import DGamma.L2R42Anchor
import DGamma.L2R42Normalize
import Data.Bool
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Successful branch of the normalizer on the actual R30 [1,2,3]
||| presentation. Only the word selection is rewritten; the finite key
||| intersection is computed against the real cut, not supplied by this proof.
export
0 originalTripleNormalSuccess : IsJust (normalizeAnchoredRelease
  (fst fixtureDictionaries) (snd fixtureDictionaries) 0 1 4 (anchorComponent True) () (registry (tripleCut 2))
  rawThreeRosterStem tripleOriginal originalTripleRoster tripleReleaseSourceValid rawBeforeRosterQuiet)
originalTripleNormalSuccess = replace
  {p = \decision => IsJust (applyAnchoredWordCandidate
    (fst fixtureDictionaries) (snd fixtureDictionaries) 0 1 4 (anchorComponent True) () (registry (tripleCut 2))
    rawThreeRosterStem tripleOriginal originalTripleRoster tripleReleaseSourceValid rawBeforeRosterQuiet decision)}
  (sym (anchorPlanOnPick (fst fixtureDictionaries) 1 [1,2,3] [2,3] PickFront
    (pickReleaseAtHead (fst fixtureDictionaries) 1 [2,3]))) ItIsJust

||| The actual value returned by the restricted normalizer; its route,
||| phases and observations are not separately chosen for this exercise.
public export
0 normalizedOriginalTriple : AnchoredNativeRelease {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
  (fst fixtureDictionaries) (snd fixtureDictionaries) 0 1 4 (anchorComponent True)
  {ambient = ()} {source = registry (tripleCut 2)} {before = [1,2,3]} {roots = [(5, anchorComponent False)]}
  {initial = registeredState 0} {oldEnd = tripleCut 7} (ownerRosterTape rawThreeRosterStem) tripleOriginal
normalizedOriginalTriple = fromJust (normalizeAnchoredRelease
  (fst fixtureDictionaries) (snd fixtureDictionaries) 0 1 4 (anchorComponent True) () (registry (tripleCut 2))
  rawThreeRosterStem tripleOriginal originalTripleRoster tripleReleaseSourceValid rawBeforeRosterQuiet) @{originalTripleNormalSuccess}
