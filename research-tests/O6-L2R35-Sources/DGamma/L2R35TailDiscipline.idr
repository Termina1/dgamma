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
