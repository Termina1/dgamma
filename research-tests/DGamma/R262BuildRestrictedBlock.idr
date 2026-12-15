module DGamma.R262BuildRestrictedBlock

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R262ActorCore
import DGamma.R262BodyInstalled
import DGamma.R262InspectExterior
import DGamma.R262OpenedCore
import DGamma.R262RestrictedObstruction
import DGamma.R262TargetCut
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce a genuine located block only if both actual exteriors and
||| final support pass. In particular, the pending root and its entire
||| remainder stay outside the body. A refusal refers to those exact cuts.
public export
0 r262BuildRestrictedBlock : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {word : List (Action name key value world error, RuleTag)} -> {position : Nat} ->
  {root : name} -> {component : Component key value world error} ->
  (cut : R262TargetCut tape position word root component) ->
  R262OpenedCore nameEq keyEq owner (targetCore cut) ->
  Either (R262RestrictedObstruction nameEq owner (targetBefore cut) (MoreTransitions (targetRootEdge cut) (targetAfterRoot cut)))
    (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape **
      ((the (DPair (SystemState name key value world error) (Transitions initial))
          (blockPreStart block ** traceBeforeBlock block) = (leftCut cut ** targetBefore cut)),
       (the (DPair (SystemState name key value world error) (\state => Transitions state final))
          (blockEnd block ** traceAfterBlock block) = (rightCut cut ** MoreTransitions (targetRootEdge cut) (targetAfterRoot cut)))))
r262BuildRestrictedBlock {name} {key} {world} {error} {value} nameEq keyEq owner {final} cut opened =
  case r262InspectExterior nameEq owner (targetBefore cut) of
    Left hit => Left (R262EarlierLifecycle hit)
    Right before => case r262InspectExterior nameEq owner (MoreTransitions (targetRootEdge cut) (targetAfterRoot cut)) of
      Left hit => Left (R262LaterLifecycle hit)
      Right after => finish before after (supportedActiveAt @{nameEq} owner final) Refl
  where
    0 finish : NoLifecycleBy owner (targetBefore cut) ->
      NoLifecycleBy owner (MoreTransitions (targetRootEdge cut) (targetAfterRoot cut)) ->
      (observed : Bool) -> supportedActiveAt @{nameEq} owner final = observed ->
      Either (R262RestrictedObstruction nameEq owner (targetBefore cut) (MoreTransitions (targetRootEdge cut) (targetAfterRoot cut)))
        (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape **
          ((the (DPair (SystemState name key value world error) (Transitions initial))
              (blockPreStart block ** traceBeforeBlock block) = (leftCut cut ** targetBefore cut)),
           (the (DPair (SystemState name key value world error) (\state => Transitions state final))
              (blockEnd block ** traceAfterBlock block) = (rightCut cut ** MoreTransitions (targetRootEdge cut) (targetAfterRoot cut)))))
    finish _ _ False inactive = Left (R262FinalUnsupported inactive)
    finish before after True active =
      Right (MkLocatedOpenEpisodeBlock (leftCut cut) (openedAt opened) (rightCut cut) (targetBefore cut)
        (actualBegin opened) (actualBody opened) (r262BodyInstalled nameEq keyEq owner (checkedBody opened))
        (ActorWithoutForcedRoots (actualBody opened) (r262ActorCore (checkedBody opened)))
        (MoreTransitions (targetRootEdge cut) (targetAfterRoot cut)) before after active
        (trans (cong (\segment => appendTransitions (targetBefore cut)
          (appendTransitions segment (MoreTransitions (targetRootEdge cut) (targetAfterRoot cut))))
          (openedCoreExact opened)) (targetCutExact cut)) ** (Refl, Refl))
