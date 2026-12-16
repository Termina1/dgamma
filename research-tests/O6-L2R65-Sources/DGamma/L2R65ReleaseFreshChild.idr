module DGamma.L2R65ReleaseFreshChild

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4DeletionChildlessInvariant
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65RetirePresent

%default total
%unbound_implicits off

||| Retire and remove the very child that survived the owner's Finish.
||| Its owning parent and provider rows are kept through both controls.
export
0 releaseFreshChild : {opened : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {birth : ChildBirth opened} -> (finish : OwnerFinished birth) -> ChildRelease finish
releaseFreshChild {opened} {birth} finish = run (finishEnd finish) Refl
  where
    Cells : Type
    Cells = Registry Nat Bool (\_ => Unit) Unit String

    row : Fiber Nat Bool (\_ => Unit) Unit String
    row = freshFiber (anchorComponent True) (ChildOf 6)

    marked : Fiber Nat Bool (\_ => Unit) Unit String
    marked = retireFiber row

    0 sixSeven : Not (the Nat 6 = 7)
    sixSeven Refl impossible

    0 fiveSeven : Not (the Nat 5 = 7)
    fiveSeven Refl impossible

    0 run : (cut : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (0 read : finishEnd finish = cut) -> ChildRelease finish
    run (MkSystemState ambient cells) read = case retirePresent (fst fixtureDictionaries) (snd fixtureDictionaries)
      7 ambient cells row childHere valid of
        (retiredChecked, retiredFound) => close retiredChecked retiredFound
      where
        markedCells : Cells
        markedCells = replaceBinding @{fst fixtureDictionaries} 7 marked cells

        0 childHere : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
          @{fst fixtureDictionaries} 7 cells = Just row
        childHere = trans (cong (\s => lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
          @{fst fixtureDictionaries} 7 (registry s)) (sym read)) (childAfterFinish finish)

        0 valid : registryWellFormed {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
          @{fst fixtureDictionaries} @{snd fixtureDictionaries} (MkSystemState ambient cells) = True
        valid = replace {p = \s => registryWellFormed {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
          @{fst fixtureDictionaries} @{snd fixtureDictionaries} s = True} read
            (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 6)
              (childBorn birth) (finishEnd finish) LFinishTag (ownerFinished finish))

        0 matchingRow : (n : Nat) -> (0 apart : Not (n = 7)) ->
          lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
            @{fst fixtureDictionaries} n (deleteBinding @{fst fixtureDictionaries} 7 markedCells) =
          lookupFiber @{fst fixtureDictionaries} n (registry (finishEnd finish))
        matchingRow n apart = trans (lookupDeleteOther @{fst fixtureDictionaries} n 7 apart markedCells)
          (trans (lookupReplaceOther @{fst fixtureDictionaries} n 7 apart marked cells)
            (cong (\s => lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
              @{fst fixtureDictionaries} n (registry s)) (sym read)))

        0 close : (0 retiredChecked : checkedApplyAction {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
          @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORetire 7) (MkSystemState ambient cells) =
            Just (ORetireTag, MkSystemState ambient markedCells)) ->
          (0 retiredFound : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
            @{fst fixtureDictionaries} 7 markedCells = Just marked) -> ChildRelease finish
        close retiredChecked retiredFound = MkChildRelease ambient markedCells
          (trans (cong (checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORetire 7)) read) retiredChecked)
          ready (ReleaseStep 7 (checkReadyLeaf (fst fixtureDictionaries) (snd fixtureDictionaries) 6 7 ambient markedCells ready
            (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 7)
              (MkSystemState ambient cells) (MkSystemState ambient markedCells) ORetireTag retiredChecked)) (ReleasesDone RootsDone))
          (trans (matchingRow 6 sixSeven) (ownerReached finish))
          (trans (matchingRow 5 fiveSeven) (providerAfterFinish finish))
          where
            ready : ReadyLeaf Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) 6 7 markedCells
            ready = MkReadyLeaf marked retiredFound Refl Refl Refl
              (hasChildReplaceFalse (fst fixtureDictionaries) 7 7 marked row cells childHere Refl
                (trans (cong (\s => hasChild {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
                  @{fst fixtureDictionaries} 7 (registry s)) (sym read)) (leafAfterFinish finish)))
