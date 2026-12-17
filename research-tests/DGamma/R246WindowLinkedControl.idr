module DGamma.R246WindowLinkedControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R222SerialCheckedReplay
import DGamma.R242Segments
import DGamma.R243OwnerBoundary
import DGamma.R244TerminalFinite
import DGamma.R244TerminalSwap
import DGamma.R244ThirdSuffixWord
import DGamma.R245ReplayCutFactorization
import DGamma.R245ThirdWindowCut
import DGamma.R245ThirdWindowOperational
import DGamma.R246ControlBirthReadback
import DGamma.R246ReadBackControl
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the real three-step window's reached bundle and occurrence map.
||| A checked Retire/Remove at a reached cut produces both rows and both
||| birth stamps, even for an attached child, without an endpoint oracle.
public export
0 r246WindowLinkedControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, sourceEnd, coreStart, cut, oldTailStart, originalEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {earlier : Transitions initial coreStart} -> {core : Transitions coreStart cut} ->
  {originalTail : Transitions oldTailStart originalEnd} -> {actor, root : name} -> {component : Component key value world error} ->
  (window : R245ThirdWindowCut name key world error value protocol nameEq keyEq source earlier core originalTail actor root component) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (controlled : name) -> {action : Action name key value world error} -> O19LocalControl controlled action ->
  (hit : LocatedActionOccurrence action (swappedTrace (terminalResult (windowThirdNode window)))) ->
  R246ControlBirthReadback name key world error value nameEq
    (finiteDerivationOccurrenceCorrespondence (DPair.fst (r245ThirdWindowOperational window))) controlled hit
r246WindowLinkedControl protocol nameEq keyEq window bundle unique controlled control hit =
  r246ReadBackControl protocol nameEq keyEq (DPair.fst (r245ThirdWindowOperational window)) bundle
    (swappedPremises (terminalResult (windowThirdNode window))) unique controlled control hit
