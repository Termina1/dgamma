module DGamma.L2R108RunOwnerControls

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R71FinishPlan
import DGamma.L2R71NativeFinishPlan
import DGamma.L2R91FixedRegistryLookupDecision
import DGamma.L2R95TransferRegistryAcceptance
import DGamma.L2R108BeginObservations
import DGamma.L2R108ChosenChildFrame
import DGamma.L2R108ProveChosenBegin
import DGamma.L2R108ProveChosenFinish
import DGamma.L2R108TakeExpected

%default total
%unbound_implicits off

||| Native Begin then native Finish on that observed Begin target. The two
||| original evaluators' dictionaries remain separate from the prior ones.
export
runOwnerControls : {name, key, world, error : Type} -> {value : key -> Type} ->
  (0 priorName : DecEq name) -> (0 priorKey : DecEq key) -> (bn, fn : DecEq name) -> (bk, fk : DecEq key) ->
  (owner, chosen, root : name) -> (moving, child : Component key value world error) ->
  (0 old, oldOpened, oldFinished : SystemState name key value world error) -> (current : SystemState name key value world error) ->
  (0 notOwner : Not (root = owner)) -> (0 notChild : Not (root = chosen)) -> (0 ownerChild : Not (owner = chosen)) ->
  (0 beginOld : checkedApplyAction @{bn} @{bk} (LBegin owner) old = Just (LBeginTag, oldOpened)) ->
  (0 finishOld : checkedApplyAction @{fn} @{fk} (LAdvance owner) oldOpened = Just (LFinishTag, oldFinished)) ->
  (0 absent : lookupFiber @{fn} {name} {key} {world} {error} {value} root (registry oldOpened) = Nothing) ->
  (0 frame : ChosenChildFrame chosen root moving (freshFiber child (ChildOf owner)) old current) ->
  (0 valid : registryWellFormed @{priorName} @{priorKey} current = True) ->
  (opened : SystemState name key value world error ** Subset (SystemState name key value world error) (\finished =>
    (checkedApplyAction @{bn} @{bk} (LBegin owner) current = Just (LBeginTag, opened),
     checkedApplyAction @{fn} @{fk} (LAdvance owner) opened = Just (LFinishTag, finished),
     ChosenChildFrame chosen root moving (freshFiber child (ChildOf owner)) oldFinished finished,
     registryWellFormed @{fn} @{fk} finished = True)))
runOwnerControls {name} {key} {world} {error} {value} priorName priorKey bn fn bk fk owner chosen root moving child
    old oldOpened oldFinished current notOwner notChild ownerChild beginOld finishOld absent frame valid =
  case takeExpected bn bk (LBegin owner) current LBeginTag
      (ChosenChildFrame chosen root moving (freshFiber child (ChildOf owner)) oldOpened)
      (proveChosenBegin bn bk owner chosen root moving child old oldOpened current notOwner ownerChild beginOld frame
        (transferRegistryAcceptance priorName bn priorKey bk current valid)) of
    Element opened began => advance opened (fst began) (snd began)
  where
    0 explainFinish : (opened : SystemState name key value world error) ->
      (0 began : checkedApplyAction @{bn} @{bk} (LBegin owner) current = Just (LBeginTag, opened)) ->
      (0 openedFrame : ChosenChildFrame chosen root moving (freshFiber child (ChildOf owner)) oldOpened opened) ->
      Subset (SystemState name key value world error) (\finished =>
        (checkedApplyAction @{fn} @{fk} (LAdvance owner) opened = Just (LFinishTag, finished),
         ChosenChildFrame chosen root moving (freshFiber child (ChildOf owner)) oldFinished finished))
    explainFinish opened began openedFrame =
      case nativeBeginObservations bn bk bk owner moving old oldOpened beginOld of
        (row ** (wasOpened, _)) => uses row (trans (fixedRegistryLookupDecision fn bn owner (registry oldOpened)) wasOpened)
      where
        0 uses : (row : Fiber name key value world error) ->
          (0 found : lookupFiber @{fn} {name} {key} {world} {error} {value} owner (registry oldOpened) = Just row) ->
          Subset (SystemState name key value world error) (\finished =>
            (checkedApplyAction @{fn} @{fk} (LAdvance owner) opened = Just (LFinishTag, finished),
             ChosenChildFrame chosen root moving (freshFiber child (ChildOf owner)) oldFinished finished))
        uses row found = proveChosenFinish fn fk owner chosen root moving child oldOpened oldFinished opened row
          notOwner notChild ownerChild found finishOld
          (planAt oldOpened row found finishOld) absent openedFrame
          (transferRegistryAcceptance bn fn bk fk opened (checkedActionTargetValid bn bk (LBegin owner) current opened LBeginTag began))
          where
            0 planAt : (at : SystemState name key value world error) -> (installed : Fiber name key value world error) ->
              (0 oldFind : lookupFiber @{fn} {name} {key} {world} {error} {value} owner (registry at) = Just installed) ->
              (0 oldRun : checkedApplyAction @{fn} @{fk} (LAdvance owner) at = Just (LFinishTag, oldFinished)) ->
              FinishPlan fn fk owner (worldState at) (registry at) installed oldFinished
            planAt (MkSystemState ambient cells) installed oldFind oldRun = nativeFinishPlan fn fk owner ambient cells installed oldFinished oldFind oldRun

    advance : (opened : SystemState name key value world error) ->
      (0 began : checkedApplyAction @{bn} @{bk} (LBegin owner) current = Just (LBeginTag, opened)) ->
      (0 openedFrame : ChosenChildFrame chosen root moving (freshFiber child (ChildOf owner)) oldOpened opened) ->
      (observed : SystemState name key value world error ** Subset (SystemState name key value world error) (\finished =>
        (checkedApplyAction @{bn} @{bk} (LBegin owner) current = Just (LBeginTag, observed),
         checkedApplyAction @{fn} @{fk} (LAdvance owner) observed = Just (LFinishTag, finished),
         ChosenChildFrame chosen root moving (freshFiber child (ChildOf owner)) oldFinished finished,
         registryWellFormed @{fn} @{fk} finished = True)))
    advance opened began openedFrame = case takeExpected fn fk (LAdvance owner) opened LFinishTag
        (ChosenChildFrame chosen root moving (freshFiber child (ChildOf owner)) oldFinished) (explainFinish opened began openedFrame) of
      Element finished auth => (opened ** Element finished (began, fst auth, snd auth,
        checkedActionTargetValid fn fk (LAdvance owner) opened finished LFinishTag (fst auth)))
