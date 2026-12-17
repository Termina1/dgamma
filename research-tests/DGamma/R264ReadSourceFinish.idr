module DGamma.R264ReadSourceFinish

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R261AdvancePrefix
import DGamma.R263SourceBodyCut
import DGamma.R264InspectAttachedCut
import DGamma.R264ReadFirstBundleRoot
import DGamma.R264SourceFinish
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect the original ActorLifecycleOnly witness itself. Only its
||| ActorWithForcedRoots branch has a core/bundle boundary or root ledger.
public export
0 r264ReadSourceFinish : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {first, final : SystemState name key value world error} -> {body : Transitions first final} ->
  {word : List (Action name key value world error, RuleTag)} ->
  ActorLifecycleOnly nameEq owner body -> AlignedTransitions name key world error value nameEq keyEq body ->
  R261AdvancePrefix owner body word -> (cut : R263SourceBodyCut body word) ->
  R264SourceFinish nameEq keyEq owner cut
r264ReadSourceFinish nameEq keyEq owner (ActorWithoutForcedRoots _ grammar) _ _ _ = R264BareSourceFinish grammar
r264ReadSourceFinish nameEq keyEq owner (ActorWithForcedRoots core grammar bundle ordered) aligned leading cut =
  R264AttachedSourceFinish core bundle grammar ordered
    (r264InspectAttachedCut nameEq keyEq owner core bundle grammar ordered aligned leading cut)
    (r264ReadFirstBundleRoot nameEq keyEq (snd (alignedAppendSplit core bundle aligned)) ordered)
