module DGamma.L2R31QuietPrefix

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.EqOrd
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R7Classifier
import DGamma.L2R7ObservedAny
import DGamma.L2R13ForcedAnchor
import DGamma.L2R18ReleaseInterval
import DGamma.L2R21Episode
import DGamma.L2R22SelectedObservations
import DGamma.L2R23ChainWord
import DGamma.L2R23SelectedPhase
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30SourceReleaseTail
import DGamma.L2R31EpisodeScan
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| A syntactic restriction on the actual prefix words: roots, child
||| births, retirements and lifecycle actions remain allowed.
public export
nonRemoveLabel : {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> Bool
nonRemoveLabel (ORemove _) = False
nonRemoveLabel _ = True
