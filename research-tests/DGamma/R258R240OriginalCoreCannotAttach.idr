module DGamma.R258R240OriginalCoreCannotAttach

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
import DGamma.R258BundleBlockedAtOpening
import Decidable.Equality

%default total
%unbound_implicits off

||| On the exact second native R240 return, no contiguous bundle at the
||| unchanged original core boundary can start with this moved foreign
||| Begin. This rules out keeping that attachment split, not every possible
||| reached owner block or every forcing justification.
public export
0 r258R240OriginalCoreCannotAttach :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final, end : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (rest : Transitions (segmentOpeningEnd (r242ActualThreeSegments protocol nameEq keyEq owner actor root component input tail premises empty)) end) ->
  Not (OrderedForcedRootBundle nameEq owner (MoreTransitions (sourceCoreHead input) (sourceCoreTail input)) []
    (MoreTransitions (segmentOpening (r242ActualThreeSegments protocol nameEq keyEq owner actor root component input tail premises empty)) rest))
r258R240OriginalCoreCannotAttach protocol nameEq keyEq owner actor root component input tail premises empty rest =
  r258BundleBlockedAtOpening (MoreTransitions (sourceCoreHead input) (sourceCoreTail input))
    (r242ActualThreeSegments protocol nameEq keyEq owner actor root component input tail premises empty) rest
