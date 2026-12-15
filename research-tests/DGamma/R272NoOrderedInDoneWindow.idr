module DGamma.R272NoOrderedInDoneWindow

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R262NativeWord
import DGamma.R264CoreCut
import DGamma.R266CrossedWidth
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R268AfterMeasured
import DGamma.R268CollectResidue
import DGamma.R268EdgeWord
import DGamma.R268ImageRibbon
import DGamma.R268NativeCut
import DGamma.R268ReadOwner
import DGamma.R268ReadWord
import DGamma.R268RibbonWord
import DGamma.R268TerminalOwner
import DGamma.R270OwnerImageRead
import DGamma.R272ExhaustedOwner
import DGamma.R272NoOrderedOverEmpty
import DGamma.R272RemainingRequest

%default total
%unbound_implicits off

||| Exhaustion with a nonempty native image rules out EVERY ordered
||| grammar at this exact post-pending owner cut, not only R271's choice.
public export
0 r272NoOrderedInDoneWindow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, first, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, at, opened : Nat} ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at) ->
  {core : Transitions first bound} -> (opening : R264CoreCut nameEq owner core opened) ->
  (walk : R266ResidualPrefix old owner (coreResidue opening) (transitionCount (coreResidue opening))) ->
  (0 done : r272RemainingRequest walk = Z) ->
  {points : List Nat} -> {firstImage : Nat} ->
  (ribbon : R268ImageRibbon (cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk)))) (firstImage :: points)) ->
  (window : R270OwnerImageRead (r268AfterMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
    (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk)) ribbon) ->
  Not (OrderedForcedRootBundle nameEq owner
    (cutFront (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk)))) []
    (cutFront (readSplit (imageRead window))))
r272NoOrderedInDoneWindow old opening walk done (R268ImageThen _ _) window =
  r272NoOrderedOverEmpty (r272ExhaustedOwner old opening walk done) (readWord (imageRead window))
