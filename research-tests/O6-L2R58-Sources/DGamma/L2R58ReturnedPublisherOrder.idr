module DGamma.L2R58ReturnedPublisherOrder

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R35LeafSuffix
import DGamma.L2R39ExtendedWindow
import DGamma.L2R44CanonicalRun
import DGamma.L2R48BoundWindows
import DGamma.L2R53NativePublisher
import DGamma.L2R53ReadySource
import Data.Fin
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Decidable
import DGamma.L2R16AnchorStates
import DGamma.L2R34Native
import DGamma.L2R39ParentStem
import DGamma.L2R42Normalize
import DGamma.L2R44SourceChoice
import DGamma.L2R45Source
import DGamma.L2R53Publisher
import DGamma.L2R54PublicationTape
import DGamma.L2R56PublisherSingleton
import DGamma.L2R56PublisherWindows
import DGamma.L2R58ExtendPhysicalOrder

%default total
%unbound_implicits off

||| Lift the checked 5-to-4 order from the supplied indexed returned
||| publisher splice. No additional target order or gap is assumed.
export
0 returnedPublisherOrderAfterSuffix :
  {0 end : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (actual : CanonicalReleaseReturn publishingReadySource) ->
  (firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  (windows : AdjacentPublisherWindows (canonicalWhole publishingReadySource actual) firstLife secondLife) ->
  (extra : Transitions (pubEnd secondLife) end) ->
  (0 foreignFive : NoLifecycleBy 5 extra) ->
  (0 foreignFour : NoLifecycleBy 4 extra) ->
  (0 activeFive : supportedActiveAt @{fst fixtureDictionaries} 5 end = True) ->
  (0 activeFour : supportedActiveAt @{fst fixtureDictionaries} 4 end = True) ->
  (order : BlockBefore Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendTransitions (appendTransitions (appendTransitions (canonicalWhole publishingReadySource actual)
      (rootFivePublicationTape firstLife))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife))) extra)
    5 4
    (extendLocatedWindow (placedWindow (fiveWindow windows)) extra Refl foreignFive activeFive)
    (extendLocatedWindow (placedWindow (fourWindow windows)) extra Refl foreignFour activeFour) **
    betweenBlocks order = betweenBlocks (fiveBeforeFour windows))
returnedPublisherOrderAfterSuffix actual firstLife secondLife windows extra foreignFive foreignFour activeFive activeFour =
  extendPhysicalOrder (placedWindow (fiveWindow windows)) (placedWindow (fourWindow windows))
    (fiveBeforeFour windows) extra foreignFive foreignFour activeFive activeFour
