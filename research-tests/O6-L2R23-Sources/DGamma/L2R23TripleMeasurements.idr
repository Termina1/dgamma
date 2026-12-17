module DGamma.L2R23TripleMeasurements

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
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R8NativeWords
import DGamma.L2R20RetireScans
import DGamma.L2R21Episode
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R22TripleEpisode
import DGamma.L2R22TripleFixture
import DGamma.L2R23TwoDelay
import DGamma.L2R23TwoDelayMeasure
import DGamma.L2R23TripleMotion
import DGamma.L2R23TripleReached
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The complete actual measurement of an arbitrary cursor of the fixture.
||| The cursor parameter includes checked nonempty root provision sets.
public export
record TripleCursorMeasurement (p, q : Nat)
  {first, last : SystemState Nat Nat (\key => Unit) Unit String}
  {trace : Transitions first last}
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Nat Unit String (\key => Unit) trace) where
  constructor MkTripleCursorMeasurement
  0 actualTripleCatalog : scanRootCatalog 0 trail =
    [MkRootCatalogEntry 5 4 (triLeaf (Just 0)), MkRootCatalogEntry (p + 6) 5 (triLeaf (Just 1)),
      MkRootCatalogEntry (q + S (p + 6)) 7 (triLeaf (Just 2))]
  0 actualTripleVector : map (\entry => rootDistance (fst triDictionaries) (snd triDictionaries) trail (catalogOrdinal entry))
    (scanRootCatalog 0 trail) = [0,p,q+p]
  0 actualTripleTotal : totalDistance (fst triDictionaries) (snd triDictionaries) trail = p + (q + p)
