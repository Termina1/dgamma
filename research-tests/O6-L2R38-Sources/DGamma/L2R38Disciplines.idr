module DGamma.L2R38Disciplines

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R33ActivationLicense
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R35TailDiscipline
import DGamma.L2R35HistoryBox
import DGamma.L2R36PlacedPair
import DGamma.L2R38ExactAppend
import DGamma.L2R38ReturnedRoot4At
import DGamma.L2R38Root45Append
import DGamma.L2R38ActualRoot45
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Preserve the historical retirement/recovery constraints in the
||| earlier discipline when extending by actual checked life only.
export
0 disciplineAfterCheckedLeaf : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (ne : DecEq name) -> (ke : DecEq key) ->
  {0 start, cut, end : SystemState name key value world error} -> {0 roster : List name} ->
  {0 past : Transitions start cut} -> (0 earlier : RegistrationDiscipline protocol ne past) ->
  (life : EmptyLeafLife ne ke roster cut end) ->
  RegistrationDiscipline protocol ne (appendTransitions past (leafLifeTrace ne ke life))
disciplineAfterCheckedLeaf protocol ne ke earlier life =
  case leafLifeDiscipline protocol ne ke life of
    (licensed, safe, _) => appendRecoveryFreeDiscipline (leafLifeTrace ne ke life) safe earlier licensed
