module DGamma.L2R35TailDiscipline

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R23ChainWord
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R33RegistrationPrefix
import DGamma.L2R35LeafSuffix
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| All obligations are about the actual checked suffix. The clean-label
||| result is used only to copy historical births from the literal prefix.
export
0 leafLifeDiscipline : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (ne : DecEq name) -> (ke : DecEq key) ->
  {0 roster : List name} -> {0 first, final : SystemState name key value world error} ->
  (suffix : EmptyLeafLife ne ke roster first final) ->
  (RegistrationDiscipline protocol ne (leafLifeTrace ne ke suffix),
   (parent : name) -> NoParentRecovery parent (leafLifeTrace ne ke suffix),
   All (\action => nonChildInsert action = True) (chainWord (leafLifeTrace ne ke suffix)))
leafLifeDiscipline protocol ne ke LeafLifeDone = (RegistrationDisciplineEnd, \_ => NoParentRecoveryEnd, [])
leafLifeDiscipline protocol ne ke {first} (LeafLifeThen {opened} {finished} actor starts ends more) =
  case leafLifeDiscipline protocol ne ke more of
    (licensed, safe, clean) =>
      (RegistrationDisciplineStep begin later () (RegistrationDisciplineStep finish (leafLifeTrace ne ke more) () licensed),
       \parent => NoParentRecoveryStep begin later (beginSafe parent)
          (NoParentRecoveryStep finish (leafLifeTrace ne ke more) (finishSafe parent) (safe parent)),
       Refl :: Refl :: clean)
  where
    0 begin : Transition first opened
    begin = Fired ne ke (LBegin actor) LBeginTag starts
    0 finish : Transition opened finished
    finish = Fired ne ke (LAdvance actor) LFinishTag ends
    0 later : Transitions opened final
    later = MoreTransitions finish (leafLifeTrace ne ke more)
    0 beginSafe : (parent : name) -> ParentRecoveryStep parent begin -> Void
    beginSafe parent (ParentLeaves eq) = case eq of Refl impossible
    beginSafe parent (ParentDivertsBefore eq) = case eq of Refl impossible
    beginSafe parent (ParentDivertsAfter eq _) = case eq of Refl impossible
    beginSafe parent (ParentRaises eq _) = case eq of Refl impossible
    0 finishSafe : (parent : name) -> ParentRecoveryStep parent finish -> Void
    finishSafe parent (ParentLeaves eq) = case eq of Refl impossible
    finishSafe parent (ParentDivertsBefore eq) = case eq of Refl impossible
    finishSafe parent (ParentDivertsAfter _ eq) = case eq of Refl impossible
    finishSafe parent (ParentRaises _ eq) = case eq of Refl impossible

||| Prepend the genuine release and root-birth spine to a disciplined,
||| child-free and nonrecovering suffix. A root must be ranked by this very
||| protocol; the witness is tied to the ordered component of its RootStep.
export
0 releaseAppendDiscipline : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (ne : DecEq name) -> (ke : DecEq key) ->
  {0 ambient : world} -> {0 source : Registry name key value world error} ->
  {children : List name} -> {roots : List (name, Component key value world error)} ->
  {0 reached, final : SystemState name key value world error} ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children roots reached) ->
  (tail : Transitions reached final) ->
  (0 ranks : All (\r => (rank : Nat ** registrationRank protocol (snd r) = Just rank)) roots) ->
  (0 licensed : RegistrationDiscipline protocol ne tail) ->
  (0 safe : (parent : name) -> NoParentRecovery parent tail) ->
  (0 clean : All (\action => nonChildInsert action = True) (chainWord tail)) ->
  (RegistrationDiscipline protocol ne (appendTransitions (releaseRouteTrace route) tail),
   (parent : name) -> NoParentRecovery parent (appendTransitions (releaseRouteTrace route) tail),
   All (\action => nonChildInsert action = True) (chainWord (appendTransitions (releaseRouteTrace route) tail)))
releaseAppendDiscipline protocol ne ke (ReleasesDone rootSteps) tail ranks licensed safe clean = rootFold rootSteps ranks
  where
    0 rootFold : {0 mid : SystemState name key value world error} ->
      {ordered : List (name, Component key value world error)} ->
      (steps : RootRoute {name} {key} {world} {error} {value} ne ke ordered mid reached) ->
      (0 ranksHere : All (\r => (rank : Nat ** registrationRank protocol (snd r) = Just rank)) ordered) ->
      (RegistrationDiscipline protocol ne (appendTransitions (rootRouteTrace steps) tail),
       (parent : name) -> NoParentRecovery parent (appendTransitions (rootRouteTrace steps) tail),
       All (\action => nonChildInsert action = True) (chainWord (appendTransitions (rootRouteTrace steps) tail)))
    rootFold RootsDone [] = (licensed, safe, clean)
    rootFold {mid} (RootStep {middle} actor component checked more) (rankNow :: ranksMore) = case rootFold more ranksMore of
      (licenseMore, safeMore, cleanMore) =>
        (RegistrationDisciplineStep step rest rankNow licenseMore,
         \parent => NoParentRecoveryStep step rest (safeRoot parent) (safeMore parent),
         Refl :: cleanMore)
      where
        0 step : Transition mid middle
        step = Fired ne ke (OInsert actor Root component) OInsertTag checked
        0 rest : Transitions middle final
        rest = appendTransitions (rootRouteTrace more) tail
        0 safeRoot : (parent : name) -> ParentRecoveryStep parent step -> Void
        safeRoot parent (ParentLeaves eq) = case eq of Refl impossible
        safeRoot parent (ParentDivertsBefore eq) = case eq of Refl impossible
        safeRoot parent (ParentDivertsAfter eq _) = case eq of Refl impossible
        safeRoot parent (ParentRaises eq _) = case eq of Refl impossible
releaseAppendDiscipline {name} {key} {world} {error} {value} {ambient} {source} {final} protocol ne ke (ReleaseStep child checked more) tail ranks licensed safe clean =
  case releaseAppendDiscipline protocol ne ke more tail ranks licensed safe clean of
    (licenseMore, safeMore, cleanMore) =>
      (RegistrationDisciplineStep step rest () licenseMore,
       \parent => NoParentRecoveryStep step rest (safeRemove parent) (safeMore parent),
       Refl :: cleanMore)
  where
    0 step : Transition {name} {key} {world} {error} {value}
      (MkSystemState ambient source) (MkSystemState ambient (deleteBinding @{ne} child source))
    step = Fired ne ke (ORemove child) ORemoveTag checked
    0 rest : Transitions {name} {key} {world} {error} {value}
      (MkSystemState ambient (deleteBinding @{ne} child source)) final
    rest = appendTransitions (releaseRouteTrace more) tail
    0 safeRemove : (parent : name) -> ParentRecoveryStep parent step -> Void
    safeRemove parent (ParentLeaves eq) = case eq of Refl impossible
    safeRemove parent (ParentDivertsBefore eq) = case eq of Refl impossible
    safeRemove parent (ParentDivertsAfter eq _) = case eq of Refl impossible
    safeRemove parent (ParentRaises eq _) = case eq of Refl impossible
