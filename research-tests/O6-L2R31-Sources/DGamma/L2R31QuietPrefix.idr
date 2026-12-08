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

||| A native window in a release-free prefix is empty for every reader and
||| component, as follows from its real labels rather than an empty catalog.
export
0 noRemoveWindow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) -> (offset, budget : Nat) ->
  (pre : Transitions initial final) -> (0 silent : All (\a => nonRemoveLabel a = True) (chainWord pre)) ->
  nativeReleaseWindow ne ke comp offset budget pre = []
noRemoveWindow ne ke comp offset Z pre silent = Refl
noRemoveWindow ne ke comp offset (S budget) NoTransitions silent = Refl
noRemoveWindow {name} {key} {world} {error} {value} {initial} ne ke comp offset (S budget)
  (MoreTransitions (Fired sourceNe sourceKe action tag checked) rest) (allowed :: later) =
  rewrite quiet action allowed in noRemoveWindow ne ke comp (S offset) budget rest later
  where
    0 quiet : (lab : Action name key value world error) -> (0 safe : nonRemoveLabel lab = True) ->
      ownChildReleaseStep ne ke comp initial lab = False
    quiet (OInsert _ _ _) safe = Refl
    quiet (ORetire _) safe = Refl
    quiet (ORemove _) safe = absurd safe
    quiet (LBegin _) safe = Refl
    quiet (LAdvance _) safe = Refl
    quiet (LDivert _) safe = Refl
    quiet (LUnload _) safe = Refl
    quiet (LLeave _) safe = Refl
