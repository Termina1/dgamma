module DGamma.L2R42NormalLaws

import Builtin
import Prelude.Basics
import Prelude.Types
import Control.Relation
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R23ChainWord
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R31QuietPrefix
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R41ReleaseScript
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleasePhase
import DGamma.L2R42Synthesis
import DGamma.L2R42Distinct
import DGamma.L2R42RosterOrder
import DGamma.L2R42NormalWord
import DGamma.L2R42Anchor
import DGamma.L2R42Normalize
import DGamma.L2R42PhaseTriple
import DGamma.L2R42Presentations
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The two stored root spines use the same literal ordered inputs. No
||| replay or equality of their states is needed for this correspondence.
export
0 fixedRootInputsMatch : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {roots : List (name, Component key value world error)} ->
  {lStart, lEnd, rStart, rEnd : SystemState name key value world error} ->
  (left : RootRoute {name} {key} {world} {error} {value} ne ke roots lStart lEnd) ->
  (right : RootRoute {name} {key} {world} {error} {value} ne ke roots rStart rEnd) ->
  SameExternalOrchestration {name} {key} {world} {error} {value} ne (rootRouteTrace left) (rootRouteTrace right)
fixedRootInputsMatch ne ke RootsDone RootsDone = SameExternalOrchestrationEnd
fixedRootInputsMatch ne ke (RootStep root comp checkedL tailL) (RootStep _ _ checkedR tailR) =
  MatchExternalInput (OInsert root Root comp)
    (Fired ne ke (OInsert root Root comp) OInsertTag checkedL) (rootRouteTrace tailL) (RootInsertStep Refl)
    (Fired ne ke (OInsert root Root comp) OInsertTag checkedR) (rootRouteTrace tailR) (RootInsertStep Refl)
    Refl Refl (fixedRootInputsMatch ne ke tailL tailR)
