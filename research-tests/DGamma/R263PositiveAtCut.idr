module DGamma.R263PositiveAtCut

import DGamma.Calculus
import DGamma.CP3
import DGamma.R262TargetCut
import Decidable.Equality

%default total
%unbound_implicits off

||| Exactly the success payload of the R262 restricted-block decision:
||| a CP3 block and both dependent exterior-cut identities.
public export
0 R263PositiveAtCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {word : List (Action name key value world error, RuleTag)} -> {position : Nat} ->
  {root : name} -> {component : Component key value world error} ->
  R262TargetCut tape position word root component -> Type
R263PositiveAtCut {name} {key} {world} {error} {value} nameEq keyEq owner {initial} {final} {tape} cut =
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape **
    ((the (DPair (SystemState name key value world error) (Transitions initial))
        (blockPreStart block ** traceBeforeBlock block) = (leftCut cut ** targetBefore cut)),
     (the (DPair (SystemState name key value world error) (\state => Transitions state final))
        (blockEnd block ** traceAfterBlock block) = (rightCut cut ** MoreTransitions (targetRootEdge cut) (targetAfterRoot cut)))))
