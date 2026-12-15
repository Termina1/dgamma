module DGamma.R272JoinedCutNotComplete

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.R239PhysicalTail
import DGamma.R268AfterMeasured
import DGamma.R268ImageRibbon
import DGamma.R268NativeCut
import DGamma.R268ReadWord
import DGamma.R268RibbonWord
import DGamma.R270OwnerImageRead
import DGamma.R272PostPendingNotBodyStart

%default total
%unbound_implicits off

||| Even a positive C21 grammar on the post-pending R270 read cannot
||| certify a complete block at that very dependent body-start cut.
||| No statement about changing the cut or finding another owner body.
public export
0 r272JoinedCutNotComplete : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, root : name} -> {component : Component key value world error} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} -> {at : Nat} ->
  (pending : R239MeasuredSite (OInsert root Root component) OInsertTag at tape) ->
  {ownerWord : List (Action name key value world error, RuleTag)} ->
  (ownerRead : R268ReadWord (cutBack (r268AfterMeasured pending)) ownerWord) ->
  {points : List Nat} -> (ribbon : R268ImageRibbon tape points) ->
  (window : R270OwnerImageRead (r268AfterMeasured pending) ownerRead ribbon) ->
  ActorLifecycleOnly nameEq owner (cutFront (readSplit (joinedRead window))) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  Not (the (cut : SystemState name key value world error ** Transitions initial cut)
    (blockStart block ** prefixToBlockOpening block) = (cutState (r268AfterMeasured pending) ** cutFront (r268AfterMeasured pending)))
r272JoinedCutNotComplete pending ownerRead ribbon window grammar block same =
  r272PostPendingNotBodyStart pending block (trans (cong (\pack => transitionCount (DPair.snd pack)) same)
    (cutWidth (r268AfterMeasured pending)))
