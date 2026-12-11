module DGamma.R227AttachedRootFrame

import DGamma.Core
import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.CP5O19InsertionInsertionRowSpike
import DGamma.R227AttachedFirstSource
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Only declared provider provisions matter to this native guard; controls/effect rows need not be equal.
public export
rootEntryProvision :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  Binding name (FiberAt name key value world error) -> CoeffectSpec key
rootEntryProvision (Bind _ fiber) = componentProvisions (fiberComponent fiber)
