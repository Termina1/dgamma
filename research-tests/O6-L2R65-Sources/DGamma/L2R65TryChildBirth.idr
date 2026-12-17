module DGamma.L2R65TryChildBirth

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP4DeletionChildlessInvariant
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R64FalseObserver
import DGamma.L2R65YieldingOwner
import DGamma.L2R65OwnerYield
import DGamma.L2R65ChildBirth

%default total
%unbound_implicits off

||| Branch on both real reached guards. A positive branch certifies the
||| True clearance and the actual child edge with rank/cursor provenance;
||| neither negative branch is reported as an executed registration.
export
0 tryChildBirth : (opened : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 actual : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 6 (registry opened) = Just
      (setFiberLifecycle (freshFiber yieldingOwner Root) (Reloading (componentProgram yieldingOwner) id (ProviderView 5 EmptyView)))) ->
  (0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} opened = True) ->
  Either
    (Either
      (provisionsDisjointFrom {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
        @{snd fixtureDictionaries} (componentProvisions (anchorComponent True)) (bindings (registry opened)) = False)
      (setFresh {key = Nat} {value = FiberAt Nat Bool (\_ => Unit) Unit String} @{fst fixtureDictionaries} 7
        (freshFiber (anchorComponent True) (ChildOf 6)) (registry opened) = Nothing))
    (ChildBirth opened)
tryChildBirth (MkSystemState ambient cells) actual valid = guard
  (provisionsDisjointFrom {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{snd fixtureDictionaries} (componentProvisions (anchorComponent True)) (bindings cells)) Refl
  where
    Cells : Type
    Cells = Registry Nat Bool (\_ => Unit) Unit String

    row : Fiber Nat Bool (\_ => Unit) Unit String
    row = freshFiber (anchorComponent True) (ChildOf 6)

    Clear : Bool -> Type
    Clear seen = provisionsDisjointFrom {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
      @{snd fixtureDictionaries} (componentProvisions (anchorComponent True)) (bindings cells) = seen

    SetResult : Type
    SetResult = CoeffectApplied {key = Nat} {value = FiberAt Nat Bool (\_ => Unit) Unit String} cells

    Read : Maybe SetResult -> Type
    Read seen = setFresh @{fst fixtureDictionaries} 7 row cells = seen

    Outcome : Type
    Outcome = Either (Either (Clear False) (Read Nothing)) (ChildBirth (MkSystemState ambient cells))

    0 notOwner : Not (the (Parent Nat) (ChildOf 6) = ChildOf 7)
    notOwner Refl impossible

    0 sixSeven : Not (the Nat 6 = 7)
    sixSeven Refl impossible

    0 fiveSeven : Not (the Nat 5 = 7)
    fiveSeven Refl impossible

    0 parentSeen : parentPresent {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
      @{fst fixtureDictionaries} (ChildOf 6) cells = True
    parentSeen = rewrite actual in Refl

    0 guard : (seen : Bool) -> (0 read : Clear seen) -> Outcome
    guard False read = Left (Left read)
    guard True read = allocate read (setFresh @{fst fixtureDictionaries} 7 row cells) Refl
      where
        0 allocate : (0 clear : Clear True) -> (seen : Maybe SetResult) -> (0 read : Read seen) -> Outcome
        allocate clear Nothing read = Left (Right read)
        allocate clear (Just applied) read = Right (MkChildBirth reached checked
          (ownerYield (MkSystemState ambient cells) actual) clear ownerAt leaf
          (keeps 6 sixSeven) (keeps 5 fiveSeven))
          where
            reached : SystemState Nat Bool (\_ => Unit) Unit String
            reached = MkSystemState ambient (coeffectAfter applied)

            0 raw : applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
              (OInsert 7 (ChildOf 6) (anchorComponent True)) (MkSystemState ambient cells) = Just (OInsertTag, reached)
            raw = rewrite parentSeen in rewrite clear in rewrite read in Refl

            0 checked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
              (OInsert 7 (ChildOf 6) (anchorComponent True)) (MkSystemState ambient cells) = Just (OInsertTag, reached)
            checked = checkedFromRaw (fst fixtureDictionaries) (snd fixtureDictionaries)
              (OInsert 7 (ChildOf 6) (anchorComponent True)) (MkSystemState ambient cells) reached OInsertTag valid raw

            0 absent : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
              @{fst fixtureDictionaries} 7 cells = Nothing
            absent = setFreshAbsent (fst fixtureDictionaries) 7 row cells applied read

            0 shape : registry reached = insertBinding @{fst fixtureDictionaries} 7 row cells absent
            shape = setFreshAfter (fst fixtureDictionaries) 7 row cells applied read

            0 ownerAt : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
              @{fst fixtureDictionaries} 7 (registry reached) = Just row
            ownerAt = trans (cong (lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
              @{fst fixtureDictionaries} 7) shape) (lookupInserted @{fst fixtureDictionaries} 7 row cells absent)

            0 leaf : hasChild {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
              @{fst fixtureDictionaries} 7 (registry reached) = False
            leaf = trans (cong (hasChild {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
              @{fst fixtureDictionaries} 7) shape)
              (hasChildInsertFalse (fst fixtureDictionaries) 7 7 (anchorComponent True) (ChildOf 6) cells absent notOwner
                (wellFormedAbsentHasNoChild (fst fixtureDictionaries) (snd fixtureDictionaries) 7 (MkSystemState ambient cells) valid absent))

            0 keeps : (other : Nat) -> (0 apart : Not (other = 7)) ->
              lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
                @{fst fixtureDictionaries} other (registry reached) = lookupFiber @{fst fixtureDictionaries} other cells
            keeps other apart = trans (cong (lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
              @{fst fixtureDictionaries} other) shape) (lookupInsertOther @{fst fixtureDictionaries} other 7 apart row cells absent)
