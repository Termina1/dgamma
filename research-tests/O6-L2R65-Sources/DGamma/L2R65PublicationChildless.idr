module DGamma.L2R65PublicationChildless

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4DeletionChildlessInvariant
import DGamma.CP4DeletionPlanSuccess
import DGamma.L2R10OrdinalData
import DGamma.L2R53NativePublisher

%default total
%unbound_implicits off

||| Follow the two checked publication edges. An inserting local update
||| is excluded by the raw evaluator's required source-row lookup.
export
0 publicationChildless : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (life : PublishedRootLife 5 False start) -> (selected : Nat) ->
  (0 before : hasChild {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} selected (registry start) = False) ->
  hasChild {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} selected (registry (pubEnd life)) = False
publicationChildless {start} life selected noChildren =
  move (LAdvance 5) (pubOpened life) (pubEnd life) LFinishTag Refl (pubFinished life) noAdvance
    (move (LBegin 5) start (pubOpened life) LBeginTag Refl (pubBegan life) noBegin noChildren)
  where
    Cells : Type
    Cells = Registry Nat Bool (\_ => Unit) Unit String

    Leaf : Cells -> Type
    Leaf cells = hasChild {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
      @{fst fixtureDictionaries} selected cells = False

    Missing : Cells -> Type
    Missing cells = lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
      @{fst fixtureDictionaries} 5 cells = Nothing

    0 noBegin : (0 absent : Missing (registry start)) -> Void
    noBegin absent = nothingIsNotJust (trans failed (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LBegin 5) start (pubOpened life) LBeginTag (pubBegan life)))
      where
        0 failed : Nothing = applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin 5) start
        failed = rewrite absent in Refl

    0 noAdvance : (0 absent : Missing (registry (pubOpened life))) -> Void
    noAdvance absent = nothingIsNotJust (trans failed (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LAdvance 5) (pubOpened life) (pubEnd life) LFinishTag (pubFinished life)))
      where
        0 failed : Nothing = applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 5) (pubOpened life)
        failed = rewrite absent in Refl

    0 frame : (source : Cells) -> {target : Cells} ->
      RegistryLocalUpdate Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) 5 source target ->
      (0 present : (0 absent : Missing source) -> Void) -> (0 leaf : Leaf source) -> Leaf target
    frame source (LocalInsert _ absent) present leaf = absurd (present absent)
    frame source (LocalReplace next {oldFiber} {oldFound} {staticParent}) present leaf =
      hasChildReplaceFalse (fst fixtureDictionaries) selected 5 next oldFiber source oldFound staticParent leaf
    frame source LocalDelete present leaf = hasChildDeleteFalse (fst fixtureDictionaries) selected 5 source leaf

    0 move : (action : Action Nat Bool (\_ => Unit) Unit String) ->
      (source, target : SystemState Nat Bool (\_ => Unit) Unit String) -> (tag : RuleTag) ->
      (0 owner : actionOwner action = 5) ->
      (0 checked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} action source = Just (tag, target)) ->
      (0 present : (0 absent : Missing (registry source)) -> Void) ->
      (0 leaf : Leaf (registry source)) -> Leaf (registry target)
    move action source target tag owner checked present leaf =
      frame (registry source) (replace {p = \n => RegistryLocalUpdate Nat Bool Unit String (\_ => Unit)
        (fst fixtureDictionaries) n (registry source) (registry target)} owner
        (systemRegistryUpdate (applyActionLocalUpdate (fst fixtureDictionaries) (snd fixtureDictionaries)
          action source target tag (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
            action source target tag checked)))) present leaf
