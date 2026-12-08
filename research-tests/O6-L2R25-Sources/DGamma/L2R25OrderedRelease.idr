module DGamma.L2R25OrderedRelease

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R20RetireScans
import DGamma.L2R21Episode
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23ChainWord
import DGamma.L2R25StableSchedule
import DGamma.L2R25OrderedAdapter
import DGamma.L2R25ReleasedGroup
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Checked conditional twin on the OLD arbitrary OrderedGroupTail input,
||| with source-only eligibility. The returned native cursor is the exact
||| old source index; the returned compact result is generated from it.
export
0 compactOrderedReleasedGroup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor, seed : name) -> {eligible : name -> Type} ->
  (seedComp : Component key value world error) ->
  {initial, boundary, first, oldEnd : SystemState name key value world error} -> {old : Transitions first oldEnd} ->
  (episode : ReleaseEpisode name key world error value ne ke actor seedComp initial boundary) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (episodePrefixTrace episode)) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke actor seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  OrderedGroupTail ne ke actor base old -> (0 classes : All (StableAlphabet actor eligible) (chainWord old)) ->
  (0 active : supportedActiveAt @{ne} actor oldEnd = True) ->
  (n : Nat ** (source : StableSchedule ne ke actor eligible base n old **
    ReleasedGroupCompaction name key world error value ne ke actor seed eligible seedComp episode base seedCheck n source))
compactOrderedReleasedGroup ne ke actor seed seedComp episode base ready seedCheck ordered classes active =
  case stableFromOrderedGroup ordered classes of
    (n ** source) => (n ** (source ** compactReleasedGroup ne ke actor seed seedComp episode base ready seedCheck n source active))
