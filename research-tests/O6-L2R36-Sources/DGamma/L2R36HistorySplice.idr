module DGamma.L2R36HistorySplice

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R35HistoryBox
import DGamma.L2R35NeutralHistories
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| H21's discipline and registration correspondence move together to
||| the exact path indices used by placement. This does not produce or
||| transport an external-input proof between the associations.
export
0 historiesAtPhysicalSplices : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {ne : DecEq name} ->
  {0 start, common, leftCut, rightCut, leftEnd, rightEnd : SystemState name key value world error} ->
  (shared : Transitions start common) ->
  (left : Transitions common leftCut) -> (right : Transitions common rightCut) ->
  (leftLife : Transitions leftCut leftEnd) -> (rightLife : Transitions rightCut rightEnd) ->
  (0 histories : RoutedHistoryBox protocol ne
    (appendTransitions shared (appendTransitions left leftLife))
    (appendTransitions shared (appendTransitions right rightLife))) ->
  RoutedHistoryBox protocol ne
    (appendTransitions (appendTransitions shared left) leftLife)
    (appendTransitions (appendTransitions shared right) rightLife)
historiesAtPhysicalSplices {protocol} {ne} shared left right leftLife rightLife histories =
  replace {p = \run => RoutedHistoryBox protocol ne (appendTransitions (appendTransitions shared left) leftLife) run}
    (sym (appendTransitionsAssociative shared right rightLife))
    (replace {p = \run => RoutedHistoryBox protocol ne run (appendTransitions shared (appendTransitions right rightLife))}
      (sym (appendTransitionsAssociative shared left leftLife)) histories)
