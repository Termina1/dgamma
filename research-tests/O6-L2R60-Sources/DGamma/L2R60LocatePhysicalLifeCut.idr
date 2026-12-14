module DGamma.L2R60LocatePhysicalLifeCut

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R35LeafSuffix
import DGamma.L2R60PhysicalLifeCut

%default total
%unbound_implicits off

||| Locate a selected pair by its actual roster occurrence, keeping the
||| two physical checks and both surrounding segments of the very tape.
public export
0 locatePhysicalLifeCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 actor : name} -> {0 roster : List name} ->
  {0 first, last : SystemState name key value world error} ->
  (run : EmptyLeafLife ne ke roster first last) ->
  Elem actor roster -> PhysicalLifeCut ne ke actor (leafLifeTrace ne ke run)
locatePhysicalLifeCut ne ke LeafLifeDone missing = void (uninhabited missing)
locatePhysicalLifeCut ne ke (LeafLifeThen {before} {opened} {finished} _ began ended tail) Here =
  MkPhysicalLifeCut before opened finished NoTransitions (leafLifeTrace ne ke tail) began ended Refl
locatePhysicalLifeCut ne ke (LeafLifeThen {before} {opened = pastOpen} {finished} head began ended tail) (There later) =
  case locatePhysicalLifeCut ne ke tail later of
    MkPhysicalLifeCut start opened through earlier suffix ownBegin ownFinish whole =>
      MkPhysicalLifeCut start opened through (MoreTransitions (Fired {before} {afterState = pastOpen} ne ke (LBegin head) LBeginTag began)
        (MoreTransitions (Fired {before = pastOpen} {afterState = finished} ne ke (LAdvance head) LFinishTag ended) earlier)) suffix ownBegin ownFinish
        (cong (\segment => MoreTransitions (Fired {before} {afterState = pastOpen} ne ke (LBegin head) LBeginTag began)
          (MoreTransitions (Fired {before = pastOpen} {afterState = finished} ne ke (LAdvance head) LFinishTag ended) segment)) whole)
