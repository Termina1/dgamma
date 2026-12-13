module DGamma.L2R58ReturnedPublisherBirths

import Data.DPair
import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R27Program
import DGamma.L2R10OrdinalData
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Native
import DGamma.L2R34Protocol
import DGamma.L2R35LeafSuffix
import DGamma.L2R38RoutedRootBirth
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R53NativePublisher
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R54PublicationTape
import DGamma.L2R56PublisherSingleton
import DGamma.L2R57ChildLife
import DGamma.L2R58PublisherChildRoster

import DGamma.L2R39ExtendedWindow
import DGamma.L2R48BoundWindows
import Data.Fin
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Decidable
import DGamma.L2R16AnchorStates
import DGamma.L2R44SourceChoice
import DGamma.L2R45Source
import DGamma.L2R56PublisherWindows

import Data.Nat
import DGamma.L2R23ChainWord
import DGamma.L2R30LeafFrames
import DGamma.L2R31QuietPrefix
import DGamma.L2R34Release
import DGamma.L2R41ReleaseScript
import DGamma.L2R41ReleasePhase
import DGamma.L2R42NormalWord
import DGamma.L2R42Anchor

%default total
%unbound_implicits off

||| Locate both actual root inserts by consuming their positions in the
||| checked returned route, then retain them on the exact longer tape.
export
0 locateReturnedPublisherBirths : (actual : CanonicalReleaseReturn publishingReadySource) ->
  (firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  (life : ChildThreeLife (pubEnd secondLife)) ->
  (LocatedActionOccurrence (OInsert 5 Root (publishingRoot False))
    (appendTransitions (canonicalWhole publishingReadySource actual)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
        (publisherChildLeafRoster firstLife secondLife life))),
   LocatedActionOccurrence (OInsert 4 Root (publishingRoot True))
    (appendTransitions (canonicalWhole publishingReadySource actual)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
        (publisherChildLeafRoster firstLife secondLife life))))
locateReturnedPublisherBirths actual firstLife secondLife life =
  fromActual actual (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
    (publisherChildLeafRoster firstLife secondLife life))
  where
    0 fromActual : {0 end : SystemState Nat Bool (\_ => Unit) Unit String} ->
      (returned : CanonicalReleaseReturn publishingReadySource) ->
      (extra : Transitions (canonicalDestination publishingReadySource returned) end) ->
      (LocatedActionOccurrence (OInsert 5 Root (publishingRoot False))
        (appendTransitions (canonicalWhole publishingReadySource returned) extra),
       LocatedActionOccurrence (OInsert 4 Root (publishingRoot True))
        (appendTransitions (canonicalWhole publishingReadySource returned) extra))
    fromActual (actor ** native) extra =
      (locateRoutedRootBirth (fst fixtureDictionaries) (snd fixtureDictionaries)
        (ownerRosterTape siblingParentStem) (reorderedRoute (nativeReturn native)) extra (There Here),
       locateRoutedRootBirth (fst fixtureDictionaries) (snd fixtureDictionaries)
        (ownerRosterTape siblingParentStem) (reorderedRoute (nativeReturn native)) extra Here)
