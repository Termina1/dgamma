module DGamma.R265SourceNeighbor

import DGamma.Calculus
import DGamma.CP3
import DGamma.R239PhysicalTail
import DGamma.R263SourceBodyCut
import DGamma.R265PostFinishCell
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Source role plus the literal post-Finish coordinate and both labels.
||| The coordinate is in the source residue with the original exterior;
||| it says nothing about a target row or target applicability.
public export
record R265SourceNeighbor
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key) (owner : name)
  {first, final, end : SystemState name key value world error} {body : Transitions first final}
  {word : List (Action name key value world error, RuleTag)}
  (cut : R263SourceBodyCut body word) (outside : Transitions final end) where
  constructor MkR265SourceNeighbor
  sourceNeighborBefore : SystemState name key value world error
  sourceNeighborAfter : SystemState name key value world error
  sourceNeighborEdge : Transition sourceNeighborBefore sourceNeighborAfter
  0 sourceNeighborAtFinish : sourceNeighborBefore = finishState cut
  0 sourceNeighborSite : R239MeasuredSite (transitionAction sourceNeighborEdge) (transitionTag sourceNeighborEdge)
    Z (appendTransitions (sourceResidue cut) outside)
  0 sourceNeighborRole : R265PostFinishCell nameEq keyEq owner sourceNeighborEdge
