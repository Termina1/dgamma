module DGamma.R243ActualNeighbor

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R230SerialRootBegin
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R240OriginalRootBegin
import DGamma.R240SealedHead
import DGamma.R240RootFinishChain
import DGamma.R242Segments
import DGamma.R242ActualSegments
import DGamma.R243ReachedActive
import DGamma.R243NeighborSite
import DGamma.R243LocateSegments
import Decidable.Equality

%default total
%unbound_implicits off

||| The complete moved production neighbor on the actual second tape.
||| The two exclusion premises and activity are about the original run.
||| The arbitrary tail is neither replaced by [] nor chosen by the caller
||| from the reached run: its replay is exactly the second node's suffix.
public export
0 r243ActualNeighbor :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  NoLifecycleBy actor (r239Front input) -> NoLifecycleBy actor tail ->
  supportedActiveAt @{nameEq} actor final = True ->
  R243NeighborSite name key world error value nameEq keyEq (r239Front input) tail actor root component
    (r242ActualThreeSegments protocol nameEq keyEq owner actor root component input tail premises empty)
r243ActualNeighbor protocol nameEq keyEq owner actor root component input tail premises empty earlier later active =
  r243LocateSegments nameEq keyEq actor root component (r239Front input) tail
    (r242ActualThreeSegments protocol nameEq keyEq owner actor root component input tail premises empty)
    earlier later (r243ReachedActive protocol nameEq keyEq owner actor root component input tail premises empty active)
