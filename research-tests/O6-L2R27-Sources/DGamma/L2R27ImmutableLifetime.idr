module DGamma.L2R27ImmutableLifetime

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.L2R23CandidateWord
import DGamma.L2R23ChainWord
import DGamma.L2R6Iteration
import DGamma.L2R23SelectedPhase
import DGamma.L2R24Lifetime
import DGamma.L2R24PhysicalRelease
import DGamma.L2R26WordBirth
import DGamma.L2R26RawCandidate
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Only a rebirth of the selected name is forbidden by this label test.
||| The evidence is not a resolved lookup, writer dictionary or end state.
public export
NoSameNameBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  name -> Action name key value world error -> Type
NoSameNameBirth subject (OInsert actor parent component) = Not (subject = actor)
NoSameNameBirth subject _ = ()
