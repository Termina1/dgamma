module DGamma.L2R26BundleControls

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3Attached
import DGamma.L2R7CatalogBirth
import DGamma.L2R20RetireScans
import DGamma.L2R21Episode
import DGamma.L2R21Grammar
import DGamma.L2R22SelectedObservations
import DGamma.L2R23CandidateWord
import DGamma.L2R23ChainWord
import DGamma.L2R24Lifetime
import DGamma.L2R26WordBirth
import DGamma.L2R26StableActivity
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Source-local accumulated membership after the actual ordered birth
||| spine. There is deliberately no accumulator supplied at the wrapper.
public export
0 bundleBirthHistory : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {owner : name} -> {older : List name} ->
  {coreStart, cut, start, end : SystemState name key value world error} ->
  {core : Transitions coreStart cut} -> {births : Transitions start end} ->
  DGamma.L2R3Attached.OrderedForcedRootBundle ne owner core older births -> List name
bundleBirthHistory {older} DGamma.L2R3Attached.ForcedBundleEnd = older
bundleBirthHistory (DGamma.L2R3Attached.ForcedBundleStep root comp edge rest label why more) = bundleBirthHistory more
