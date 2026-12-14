module DGamma.R246WindowRetainedPrefix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R236NativeTape
import DGamma.R239SourceTail
import DGamma.R240OriginalRootBegin
import DGamma.R242Segments
import DGamma.R243OwnerBoundary
import DGamma.R244TerminalSwap
import DGamma.R245ThirdWindowCut
import DGamma.R246OriginalTerminalPrefix
import DGamma.R246ThirdNativePrefix
import Decidable.Equality

%default total
%unbound_implicits off

||| Equality of the native slices strictly before the terminal, between
||| the real original R239 trace and the third returned trace. Thus any
||| attached registration or control already inside this slice retains its
||| exact checked edge and source state, not just its ordinal or raw name.
public export
0 r246WindowRetainedPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {end : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) end) ->
  (sourceBundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  (window : R245ThirdWindowCut name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)
    (sourceEarlier input) (MoreTransitions (sourceCoreHead input) (sourceCoreTail input)) tail actor root component) ->
  r236TakeNative (transitionCount (appendTransitions (sourceEarlier input) (ownerBeforeLast (terminalBoundary (windowThirdNode window)))))
    (swappedTrace (terminalResult (windowThirdNode window))) =
  r236TakeNative (transitionCount (appendTransitions (sourceEarlier input) (ownerBeforeLast (terminalBoundary (windowThirdNode window)))))
    (r240OriginalWithTail input tail)
r246WindowRetainedPrefix protocol nameEq keyEq owner actor root component input tail sourceBundle window =
  trans (r246ThirdNativePrefix (windowThirdNode window))
    (sym (r246OriginalTerminalPrefix input tail
      (originalDecomposition (r240FirstSwap protocol nameEq keyEq owner actor root component input tail sourceBundle))
      (ownerBeforeLast (terminalBoundary (windowThirdNode window)))
      (ownerTerminal (terminalBoundary (windowThirdNode window))) (ownerTerminalSplit (terminalBoundary (windowThirdNode window)))))
