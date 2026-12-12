module DGamma.R240ActualOutcome

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.R236NativeTape
import DGamma.R230SerialRootBegin
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R239PhysicalTail
import DGamma.R240OriginalRootBegin
import DGamma.R240SealedHead
import DGamma.R240RootFinishChain
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Three typed, absolute, physical positions on one actual tape, measured
||| after the retained earlier/core frame rather than from an action word.
public export
record R240ReachedSites
  {name, key, world, error : Type} {value : key -> Type}
  {initial, final : SystemState name key value world error}
  (actor, root : name) (component : Component key value world error)
  (cut : Nat) (tape : Transitions initial final) where
  constructor MkR240ReachedSites
  reachedBeginSite : R239MeasuredSite (LBegin actor) LBeginTag cut tape
  reachedFinishSite : R239MeasuredSite (LAdvance actor) LFinishTag (cut + 1) tape
  reachedRootSite : R239MeasuredSite (OInsert root Root component) OInsertTag (cut + 2) tape
