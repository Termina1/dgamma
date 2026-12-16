module DGamma.L2R110RetiredChildLookup

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R91FixedRegistryLookupDecision
import DGamma.L2R108ChildBornLookup
import DGamma.L2R108OwnerChildDistinct
import DGamma.L2R108ForeignLookupObserved
import DGamma.L2R108ChildRetiredLookup

%default total
%unbound_implicits off

||| Follow the inserted row through the actual owner controls and Retire.
||| LAdvance/LFinishTag can be effectful: apply the foreign-row theorem
||| to the checked edge, not any equality of worlds or of whole states.
export
0 retiredChildLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (observe, insN, beginN, finishN, retireN : DecEq name) ->
  (insK, beginK, finishK, retireK : DecEq key) -> (owner, child : name) ->
  (comp : Component key value world error) -> (a, b, c, d, e : SystemState name key value world error) ->
  (0 inserted : checkedApplyAction @{insN} @{insK} (OInsert child (ChildOf owner) comp) a = Just (OInsertTag, b)) ->
  (0 opened : checkedApplyAction @{beginN} @{beginK} (LBegin owner) b = Just (LBeginTag, c)) ->
  (0 finished : checkedApplyAction @{finishN} @{finishK} (LAdvance owner) c = Just (LFinishTag, d)) ->
  (0 retired : checkedApplyAction @{retireN} @{retireK} (ORetire child) d = Just (ORetireTag, e)) ->
  lookupFiber @{observe} {name} {key} {value} {world} {error} child (registry e) =
    Just (retireFiber (freshFiber comp (ChildOf owner)))
retiredChildLookup {name} {key} {value} {world} {error} observe insN beginN finishN retireN insK beginK finishK retireK
    owner child comp a b c d e inserted opened finished retired =
  checkedChildRetireLookup retireN observe retireK child (freshFiber comp (ChildOf owner)) d e
    (trans (fixedRegistryLookupDecision retireN observe child (registry d)) beforeRetire) retired
  where
    0 apart : Not (child = owner)
    apart same = ownerChildDistinct insN insK owner child comp a b inserted (sym same)

    0 beforeRetire : lookupFiber @{observe} {name} {key} {value} {world} {error} child (registry d) =
      Just (freshFiber comp (ChildOf owner))
    beforeRetire = trans (foreignLookupObserved finishN observe finishK child (LAdvance owner) LFinishTag c d apart finished)
      (trans (foreignLookupObserved beginN observe beginK child (LBegin owner) LBeginTag b c apart opened)
        (checkedChildBirthLookup insN observe insK owner child comp a b inserted))
