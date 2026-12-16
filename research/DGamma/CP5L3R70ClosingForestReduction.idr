module DGamma.CP5L3R70ClosingForestReduction

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7CheckedWordCapital
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R13EmptySupportOrder
import DGamma.CP5L3R13EndpointActiveSame
import DGamma.CP5L3R14ReplayFromDiscipline
import DGamma.CP5L3R14EmptyLifecycleCoverage
import DGamma.CP5L3R70ClosingForest
import DGamma.CP5L3R70ClosingForestDiscipline
import DGamma.CP5L3R70ClosingForestProtocol
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

export
0 forestHealth : (side : Bool) ->
  ( quiet @{forestNames} @{forestKeys} (forestFinal side) = True
  , noFailedFibers (forestFinal side) = True )
forestHealth False = (Refl, Refl)
forestHealth True = (Refl, Refl)

0 forestEmptySupport : (side : Bool) -> supportSet {name = Nat} {key = Void} {value = const Unit}
  {world = Unit} {error = Void} @{forestNames} @{forestKeys} (forestFinal side) = []
forestEmptySupport False = Refl
forestEmptySupport True = Refl

0 forestInactive : (side : Bool) -> (actor : Nat) ->
  supportedActiveAt {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{forestNames} actor (forestFinal side) = False
forestInactive False Z = Refl
forestInactive False (S Z) = Refl
forestInactive False (S (S Z)) = Refl
forestInactive False (S (S (S Z))) = Refl
forestInactive False (S (S (S (S _)))) = Refl
forestInactive True Z = Refl
forestInactive True (S Z) = Refl
forestInactive True (S (S Z)) = Refl
forestInactive True (S (S (S Z))) = Refl
forestInactive True (S (S (S (S _)))) = Refl

export
0 forestUnsupported : (side : Bool) -> (actor : Nat) ->
  isSupported {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{forestNames} @{forestKeys} actor (forestFinal side) = False
forestUnsupported side actor = cong (listMember @{forestNames} actor) (forestEmptySupport side)

public export
0 forestPremises : (side : Bool) -> CanonicalizationPremises Nat Void Unit Void (const Unit)
  forestProtocol forestNames forestKeys (forestTrace side)
forestPremises side = case l3r7CheckedWordCapital (forestLabels side) of
  (aligned, totality) => case forestHealth side of
    (quietEnd, noFailure) => MkCanonicalizationPremises
      (l3r14ReplayFromDiscipline forestProtocol forestNames forestKeys (forestTrace side) aligned
        (forestDiscipline side) Refl Refl quietEnd noFailure totality (forestIndependent side)
        (\actor => trans (forestUnsupported side actor) (sym (forestInactive side actor))))

public export
0 ForestReduction : Bool -> Type
ForestReduction side = ClosingFreeReduction Nat Void Unit Void (const Unit) forestProtocol
  forestNames forestKeys (forestTrace side)

||| Use the real Lemma 72 deletion induction for both nested closing forests.
public export
0 forestReduction : (side : Bool) -> ForestReduction side
forestReduction side = deleteAllClosingEpisodesSpike forestNames forestKeys forestProtocol (forestTrace side) (forestPremises side)

0 forestReducedUnsupported : (side : Bool) -> (reduction : ForestReduction side) -> (actor : Nat) ->
  isSupported {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{forestNames} @{forestKeys} actor (reducedFinal reduction) = False
forestReducedUnsupported side reduction actor =
  trans (replaySupportMatchesActive (chainReplayCapital (reducedPremises reduction)) actor)
    (trans (sym (l3r13EndpointActiveSame forestNames forestKeys (cumulativeEndpoint reduction) actor))
      (forestInactive side actor))

public export
0 forestOrdering : (side : Bool) -> (reduction : ForestReduction side) ->
  SupportOrderingCapital Nat Void Unit Void (const Unit) forestNames forestKeys (reducedFinal reduction)
forestOrdering side reduction = MkSupportOrderingCapital []
  (l3r13EmptySupportOrder forestNames forestKeys (reducedFinal reduction) (forestReducedUnsupported side reduction))

export
0 forestReductionCoverage : (side : Bool) -> (reduction : ForestReduction side) ->
  LifecycleActorsCovered [] (reducedTrace reduction)
forestReductionCoverage side reduction = l3r14EmptyLifecycleCoverage (reducedTrace reduction)
  (\actor => unsupportedTakesNoLifecycle
    (closingFreeTraceShapeSpike forestNames forestKeys forestProtocol (reducedTrace reduction)
      (reducedClosingFree reduction) (chainReplayCapital (reducedPremises reduction)))
    actor (forestReducedUnsupported side reduction actor))
