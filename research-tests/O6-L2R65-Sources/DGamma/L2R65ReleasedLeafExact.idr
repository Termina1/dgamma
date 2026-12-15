module DGamma.L2R65ReleasedLeafExact

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30LeafFrames
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease

%default total
%unbound_implicits off

||| Identify the ReadyLeaf payload from the checked Retire itself.
||| This authenticates the declared True overlap on the Remove source.
export
0 releasedLeafExact : {opened : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {birth : ChildBirth opened} -> {finish : OwnerFinished birth} -> (release : ChildRelease finish) ->
  leafFiber (childReady release) = retireFiber (freshFiber (anchorComponent True) (ChildOf 6))
releasedLeafExact {finish} release = justInjective (trans (sym (leafFound (childReady release)))
  (trans (cong (\state => lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 7 (registry state)) (sym sameCut))
    (lookupReplacedFiber @{fst fixtureDictionaries} 7 child (retireFiber child) (registry (finishEnd finish))
      (childAfterFinish finish))))
  where
    child : Fiber Nat Bool (\_ => Unit) Unit String
    child = freshFiber (anchorComponent True) (ChildOf 6)

    rawEnd : SystemState Nat Bool (\_ => Unit) Unit String
    rawEnd = MkSystemState (worldState (finishEnd finish))
      (replaceBinding @{fst fixtureDictionaries} 7 (retireFiber child) (registry (finishEnd finish)))

    0 raw : applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORetire 7) (finishEnd finish) =
      Just (ORetireTag, rawEnd)
    raw = rewrite childAfterFinish finish in Refl

    0 sameCut : rawEnd = MkSystemState (releaseWorld release) (releaseCells release)
    sameCut = cong snd (justInjective (trans (sym raw)
      (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 7) (finishEnd finish)
        (MkSystemState (releaseWorld release) (releaseCells release)) ORetireTag (childRetired release))))
