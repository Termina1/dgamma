module DGamma.L2R58PublisherBirthBeforeTail

import Data.DPair
import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R33ActivationPlacement
import DGamma.L2R33LocatedPrefix
import DGamma.L2R34Native
import DGamma.L2R35AppendedRootPlacement
import DGamma.L2R35LeafSuffix
import DGamma.L2R44CanonicalRun
import DGamma.L2R53NativePublisher
import DGamma.L2R53ReadySource
import DGamma.L2R54PublicationTape
import DGamma.L2R56PublisherSingleton
import DGamma.L2R57ChildLife
import DGamma.L2R58PublisherChildRoster

import DGamma.L2R39ExtendedWindow
import DGamma.L2R48BoundWindows
import Data.Fin
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Decidable
import DGamma.L2R16AnchorStates
import DGamma.L2R39ParentStem
import DGamma.L2R42Normalize
import DGamma.L2R44SourceChoice
import DGamma.L2R45Source
import DGamma.L2R53Publisher
import DGamma.L2R56PublisherWindows

%default total
%unbound_implicits off

||| A birth on the literal checked roster append is in the returned
||| prefix. PublisherChildTape separately identifies this append with
||| the left-associated longer execution; no execution equality is assumed.
export
0 publisherBirthBeforeTail : (actual : CanonicalReleaseReturn publishingReadySource) ->
  (firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  (life : ChildThreeLife (pubEnd secondLife)) ->
  {0 root : Nat} -> {0 comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp)
    (appendTransitions (canonicalWhole publishingReadySource actual)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
        (publisherChildLeafRoster firstLife secondLife life)))) ->
  LT (locatedActionOrdinal birth) (transitionCount (canonicalWhole publishingReadySource actual))
publisherBirthBeforeTail actual firstLife secondLife life birth =
  prefixLocationBound birth
    (rootBeforeLeafTail (fst fixtureDictionaries) (snd fixtureDictionaries)
      (canonicalWhole publishingReadySource actual) (publisherChildLeafRoster firstLife secondLife life) birth)
