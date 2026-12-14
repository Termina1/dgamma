module DGamma.L2R62ReturnedAttachedIteration

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionPremiseSplit
import DGamma.L2R10OrdinalData
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R35LeafSuffix
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R53NativePublisher
import DGamma.L2R53TotalChecker
import DGamma.L2R56FourFrame
import DGamma.L2R57ChildLife
import DGamma.L2R57ChildFrame
import DGamma.L2R58PublisherChildRoster
import DGamma.L2R60PublisherLifeForeignCell
import DGamma.L2R61ReturnedRosterExchange
import DGamma.L2R39ParentStem
import DGamma.L2R54CheckedRootFive
import DGamma.L2R54PublicationTape
import DGamma.L2R54ReturnedRootFiveBase
import Data.Fin
import Data.List.Elem
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R44SourceChoice
import DGamma.L2R53CanonicalCall
import DGamma.L2R53BaseTotal
import DGamma.L2R54LastRoot
import Data.List.Quantifiers
import DGamma.L2R23ChainWord
import DGamma.L2R31QuietPrefix
import DGamma.L2R34Native
import DGamma.L2R53ReleaseTotal
import DGamma.L2R53PrefixTotal
import Data.Nat
import Decidable.Decidable
import DGamma.L2R30LeafFrames
import DGamma.L2R41ReleaseScript
import DGamma.L2R42NormalWord
import DGamma.L2R41ReleasePhase
import DGamma.L2R42Anchor
import DGamma.L2R45Source
import DGamma.L2R56PublisherSingleton
import DGamma.L2R56CheckedFour
import DGamma.L2R56FiveRetention
import DGamma.L2R56ReturnedPublishers
import DGamma.L2R57ActualChildLife
import DGamma.L2R58PublisherChildTape
import DGamma.L2R60PublisherStageRead
import DGamma.L2R60RoutedPublisherReads
import DGamma.L2R60WholeReleasePrefixCut
import DGamma.L2R34Release
import DGamma.L2R53ReplaceRootSuffix
import DGamma.CP4RuntimeBindings
import DGamma.L2R60CheckedPhasedLifeMotion
import DGamma.L2R62NativeLifecycleOwners
import DGamma.L2R62NativeLifecycleOwnersAppend
import DGamma.L2R62RouteLifecycleOwnersEmpty
import Data.Nat
import DGamma.L2R62ReadThreePhysicalPairs
import DGamma.L2R62ThreeNativeLifeWord
import DGamma.L2R62LifeColumnDebt
import DGamma.L2R62LifeOrderDebt
import DGamma.L2R62AttachedFixtureOrder
import DGamma.L2R62ReturnedBaseLifecycleWord
import DGamma.L2R60CheckedPhasedLifeMotion
import DGamma.L2R62NativePairExchangeDebt
import DGamma.L2R62ReturnedTargetDebtZero
import DGamma.L2R62PhasePreservingLifeStep
import DGamma.L2R62PhaseLifeIteration

%default total
%unbound_implicits off

||| One actual phase-preserving iteration step to zero debt under the
||| stated policy. The step uses the returned exchange's own two tapes,
||| including its all-entry phase evidence on both tapes.
export
0 returnedAttachedIteration : (motion : ReturnedRosterExchange publishingReadySource) ->
  (PhaseLifeIteration (fst fixtureDictionaries) (snd fixtureDictionaries) attachedFixtureInversion
    (canonicalWhole publishingReadySource (exchangeActual motion))
    (publisherChildLeafRoster (exchangeFive motion) (exchangeFour motion) (exchangeChild motion)) (exchangeTarget motion) 1,
   lifeOrderDebt attachedFixtureInversion (nativeLifecycleOwners
     (appendTransitions (canonicalWhole publishingReadySource (exchangeActual motion))
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
         (publisherChildLeafRoster (exchangeFive motion) (exchangeFour motion) (exchangeChild motion))))) = 4,
   lifeOrderDebt attachedFixtureInversion (nativeLifecycleOwners
     (appendTransitions (canonicalWhole publishingReadySource (exchangeActual motion))
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget motion)))) = 0)
returnedAttachedIteration motion =
  (PhaseLifeStep (MkPhasePreservingLifeStep (exchangeObservation motion) descent) PhaseLifeDone, four, zero)
  where
    0 sourceDebt, targetDebt : Nat
    sourceDebt = lifeOrderDebt attachedFixtureInversion (nativeLifecycleOwners
      (appendTransitions (canonicalWhole publishingReadySource (exchangeActual motion))
        (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
          (publisherChildLeafRoster (exchangeFive motion) (exchangeFour motion) (exchangeChild motion)))))
    targetDebt = lifeOrderDebt attachedFixtureInversion (nativeLifecycleOwners
      (appendTransitions (canonicalWhole publishingReadySource (exchangeActual motion))
        (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget motion))))

    0 zero : targetDebt = 0
    zero = returnedTargetDebtZero (exchangeActual motion) (exchangeTarget motion)

    0 four : sourceDebt = 4
    four = trans (nativePairExchangeDebt (fst fixtureDictionaries) (snd fixtureDictionaries) attachedFixtureInversion
      (canonicalWhole publishingReadySource (exchangeActual motion))
      (publisherChildLeafRoster (exchangeFive motion) (exchangeFour motion) (exchangeChild motion))
      (exchangeTarget motion) Refl Refl) (cong (\n => S (S (S (S n)))) zero)

    0 descent : LT targetDebt sourceDebt
    descent = replace {p = LT targetDebt} (sym four)
      (replace {p = \x => LT x 4} (sym zero) (LTESucc LTEZero))
