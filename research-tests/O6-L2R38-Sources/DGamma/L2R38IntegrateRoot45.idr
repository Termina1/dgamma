module DGamma.L2R38IntegrateRoot45

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R5Extensional
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R33ReachedRegistration
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R35HistoryBox
import DGamma.L2R36PlacedPair
import DGamma.L2R38ExactAppend
import DGamma.L2R38ReturnedRoot4At
import DGamma.L2R38Root45Append
import DGamma.L2R38ActualRoot45
import DGamma.L2R38Root45Cells
import DGamma.L2R38PairedRoot45Cells
import DGamma.L2R38FinalEndpoint
import DGamma.L2R38Disciplines
import DGamma.L2R38PairPlacement45
import DGamma.L2R38SupportRoster
import DGamma.L2R38SharedHistory
import DGamma.L2R38GenerationAfter45
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| All retained evidence has these exact two trajectories as indices.
||| The support state is the terminal of the original AB constituent.
public export
record Root45Integration {0 aEnd, bEnd : SystemState Nat Bool (\key => Unit) Unit String}
  (0 original : Transitions (siblingState 0) aEnd) (0 reached : Transitions (siblingState 0) bEnd) where
  constructor MkRoot45Integration
  0 original45Order : LinearizesSupport Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
    (snd fixtureDictionaries) aEnd [0,3,4,5]
  0 extended45History : RoutedHistoryBox (finiteSiblingProtocol [Just True, Just False, Nothing])
    (fst fixtureDictionaries) original reached
  0 full45Placement : CanonicalInputPlacement Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
    (snd fixtureDictionaries) aEnd [0,3,4,5] original reached
  0 extended45Endpoints : RegistryExtensional Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) aEnd bEnd
