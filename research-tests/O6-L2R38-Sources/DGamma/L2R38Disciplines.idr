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

||| Both disciplines are indexed by the genuine two-stage pair. The
||| historical protocol and the left/right roles are unchanged.
export
0 pairedDisciplinesAfter45 :
  {0 aCut, bCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> {0 reached : Transitions (siblingState 0) bCut} ->
  (0 before : RoutedHistoryBox (finiteSiblingProtocol [Just True, Just False, Nothing])
    (fst fixtureDictionaries) original reached) ->
  (stage4 : PhysicalLeafAppend 4 original reached) -> (stage5 : Root5OnStage stage4) ->
  (RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries)
    (appendTransitions
      (appendTransitions original (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (originalLeaf stage4)))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (originalLeaf (root5InRoot45 stage5)))),
   RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries)
    (appendTransitions
      (appendTransitions reached (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf stage4)))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root5InRoot45 stage5)))))
pairedDisciplinesAfter45 before stage4 stage5 =
  (advance (advance (originalDiscipline before) (originalLeaf stage4)) (originalLeaf (root5InRoot45 stage5)),
   advance (advance (actualDiscipline before) (reachedLeaf stage4)) (reachedLeaf (root5InRoot45 stage5)))
  where
    0 advance : {0 cut, end : SystemState Nat Bool (\key => Unit) Unit String} -> {0 roster : List Nat} ->
      {0 past : Transitions (siblingState 0) cut} ->
      (0 before : RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries) past) ->
      (life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) roster cut end) ->
      RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries)
        (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))
    advance previous life = disciplineAfterCheckedLeaf (finiteSiblingProtocol [Just True, Just False, Nothing])
      (fst fixtureDictionaries) (snd fixtureDictionaries) previous life
