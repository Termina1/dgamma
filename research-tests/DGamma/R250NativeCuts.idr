module DGamma.R250NativeCuts

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Candidate coordinates, not transition witnesses. Roots are 0,1,2;
||| slot 3 is reserved for 0's actual yielded child. The common prefix
||| ends at cut 8 after the child finishes; only roots 1 and 2 move later.
public export
r250Cut : Nat -> SystemState Nat R45Key R45Value Unit String
r250Cut ordinal = MkSystemState () (cut ordinal)
  where
    rootOne : Registry Nat R45Key R45Value Unit String
    rootOne = insertBinding @{r45NameEq} 1 (freshFiber r45Child Root) r45AfterParentRegistry Refl

    roots : Registry Nat R45Key R45Value Unit String
    roots = insertBinding @{r45NameEq} 2 (freshFiber r45Child Root) rootOne Refl

    opened : Registry Nat R45Key R45Value Unit String
    opened = replaceBinding @{r45NameEq} 0 r45ParentBegun roots

    birth : Registry Nat R45Key R45Value Unit String
    birth = insertBinding @{r45NameEq} 3 r45ChildFresh opened Refl

    parentDone : Registry Nat R45Key R45Value Unit String
    parentDone = replaceBinding @{r45NameEq} 0
      (setFiberRuntime r45ParentBegun
        (restrictOwnedPreservingOrder @{r45KeyEq} r45Spec (ownedValues (fiberTable r45ParentBegun)))
        (Active (pushLocalUndo @{r45KeyEq} r45Spec id id) EmptyView)) birth

    childDone : Registry Nat R45Key R45Value Unit String
    childDone = replaceBinding @{r45NameEq} 3 (setFiberLifecycle r45ChildFresh (Active id EmptyView)) parentDone

    rootOneDone : Registry Nat R45Key R45Value Unit String
    rootOneDone = replaceBinding @{r45NameEq} 1 (MkFiber r45Child Root False emptyOwned (Active id EmptyView)) childDone

    cut : Nat -> Registry Nat R45Key R45Value Unit String
    cut Z = r45InitialRegistry
    cut (S Z) = r45AfterParentRegistry
    cut (S (S Z)) = rootOne
    cut (S (S (S Z))) = roots
    cut (S (S (S (S Z)))) = opened
    cut (S (S (S (S (S Z))))) = birth
    cut (S (S (S (S (S (S Z)))))) = parentDone
    cut (S (S (S (S (S (S (S Z))))))) =
      replaceBinding @{r45NameEq} 3 (setFiberLifecycle r45ChildFresh (Reloading [] id EmptyView)) parentDone
    cut (S (S (S (S (S (S (S (S Z)))))))) = childDone
    cut (S (S (S (S (S (S (S (S (S Z))))))))) =
      replaceBinding @{r45NameEq} 1 (MkFiber r45Child Root False emptyOwned (Reloading [] id EmptyView)) childDone
    cut (S (S (S (S (S (S (S (S (S (S Z)))))))))) = rootOneDone
    cut (S (S (S (S (S (S (S (S (S (S (S Z))))))))))) =
      replaceBinding @{r45NameEq} 2 (MkFiber r45Child Root False emptyOwned (Reloading [] id EmptyView)) rootOneDone
    cut (S (S (S (S (S (S (S (S (S (S (S (S later)))))))))))) =
      replaceBinding @{r45NameEq} 2 (MkFiber r45Child Root False emptyOwned (Active id EmptyView)) rootOneDone
