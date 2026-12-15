module DGamma.L2R90ChildGuardsAtEarlyRoot

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R76RootInsertSnapshot
import DGamma.L2R85CheckedInsertGuards
import DGamma.L2R86OverlayLookup
import DGamma.L2R86RootOverlay
import DGamma.L2R90InsertViewParent

%default total
%unbound_implicits off

||| The actual early target satisfies Child5's three native source
||| guards. No predicted evaluator target or specialization of the view
||| eliminator is needed here.
export
0 childGuardsAtEarlyRoot :
  (root : Nat) -> (comp : Component Bool (\_ => Unit) Unit String) ->
  (before, born, early : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 notChild : Not (root = 5)) -> (0 notOwner : Not (root = 2)) ->
  (0 original : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert 5 (ChildOf 2) (smallComponent False)) before = Just (OInsertTag, born)) ->
  (0 inserted : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert root Root comp) before = Just (OInsertTag, early)) ->
  (lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 5 (registry early) = Nothing,
   (parentPresent @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} (ChildOf 2) (registry early) &&
    provisionsDisjointFrom @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} (componentProvisions (smallComponent False)) (bindings (registry early))) = True)
childGuardsAtEarlyRoot root comp (MkSystemState ambient base) born early notChild notOwner original inserted =
  (trans (overlayLookup (fst fixtureDictionaries) 5 root (\same => notChild (sym same)) comp
      (MkSystemState ambient base) early overlay)
    (fst (checkedInsertGuards (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (ChildOf 2) (smallComponent False)
      (MkSystemState ambient base) born original)),
   trans (cong (\b => b && provisionsDisjointFrom @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit}
      {error = String} {value = \_ => Unit} (componentProvisions (smallComponent False)) (bindings (registry early)))
      (trans (cong isJust (overlayLookup (fst fixtureDictionaries) 2 root (\same => notOwner (sym same)) comp
        (MkSystemState ambient base) early overlay)) oldParent)) (emptyDecl (bindings (registry early))))
  where
    0 overlay : runtimeSnapshot early = rootOverlay root comp (runtimeSnapshot (MkSystemState ambient base))
    overlay = rootInsertSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries) root comp
      (MkSystemState ambient base) early OInsertTag inserted

    0 oldParent : parentPresent @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} (ChildOf 2) base = True
    oldParent = insertViewParent (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (ChildOf 2) (smallComponent False) ambient base
      (foreignInsertPlanView (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (ChildOf 2) (smallComponent False)
        ambient base OInsertTag born (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
          (OInsert 5 (ChildOf 2) (smallComponent False)) (MkSystemState ambient base) born OInsertTag original))

    0 emptyDecl : (entries : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String))) ->
      provisionsDisjointFrom @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
        {value = \_ => Unit} (componentProvisions (smallComponent False)) entries = True
    emptyDecl [] = Refl
    emptyDecl (Bind _ _ :: rest) = emptyDecl rest
