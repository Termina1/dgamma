module DGamma.L2R109OriginBirth

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R104OriginSlot
import DGamma.L2R108OldRequestWord
import DGamma.L2R108ReachedCore
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109WholeRelocation
import DGamma.L2R104NativeActionWord
import DGamma.L2R104WordAt
import DGamma.L2R104LocateActionWord
import DGamma.L2R104ActionWordAtLocated
import DGamma.L2R109RelocatedActionAtOrChild
import DGamma.L2R109OldChildSite
import DGamma.L2R109ReachedChildSite

%default total
%unbound_implicits off

||| Native insertion preimage. Use full action at ordinary destinations;
||| use the actual old Child occurrence at the unique exceptional slot.
export
0 originBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {owner, child, root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) ->
  {0 prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)} ->
  (run : WholeRelocation owner child root moving birth cut prior) ->
  (n : name) -> (p : Parent name) -> (c : Component key value world error) ->
  (seen : LocatedActionOccurrence (OInsert n p c) (wholeTape run)) ->
  (op : Parent name ** oc : Component key value world error **
    site : LocatedActionOccurrence (OInsert n op oc) tape ** locatedActionOrdinal site = originSlot k (locatedActionOrdinal seen))
originBirth {name} {key} {world} {error} {value} {tape} {owner} {child} birth {k} cut run n p c seen =
  case relocatedActionAtOrChild birth cut run (locatedActionOrdinal seen) of
    Left same => case locateActionWord tape (OInsert n p c) (originSlot k (locatedActionOrdinal seen))
        (trans same (actionWordAtLocated (OInsert n p c) seen)) of
      (site ** exact) => (p ** c ** site ** exact)
    Right childAt => case reachedChildSite birth cut run of
      (newChild ** reachedAt) => case oldChildSite birth cut run of
        (oldComp ** oldChild ** oldAt) => attachChild oldComp oldChild
          (onlyJust (trans (sym (trans (cong (\i => rawInsertionNameAt name key world error value i (wholeTape run))
            (trans childAt (sym reachedAt))) (rawInsertionNameAtLocated name key world error value (wholeTape run)
              child (ChildOf owner) (selectedChild (movedCore run)) newChild)))
            (rawInsertionNameAtLocated name key world error value (wholeTape run) n p c seen)))
          (trans oldAt (sym (trans (cong (originSlot k) childAt) (childOrigin k))))
  where
    0 childOrigin : (cutAt : Nat) -> originSlot cutAt (cutAt + 1) = cutAt
    childOrigin Z = Refl
    childOrigin (S j) = cong S (childOrigin j)

    0 onlyJust : {0 x, y : name} -> Just x = Just y -> x = y
    onlyJust Refl = Refl

    0 attachChild : (oldComp : Component key value world error) ->
      (oldSite : LocatedActionOccurrence (OInsert child (ChildOf owner) oldComp) tape) ->
      {0 actor : name} -> (0 same : child = actor) ->
      (0 at : locatedActionOrdinal oldSite = originSlot k (locatedActionOrdinal seen)) ->
      (parent : Parent name ** comp : Component key value world error **
        site : LocatedActionOccurrence (OInsert actor parent comp) tape ** locatedActionOrdinal site = originSlot k (locatedActionOrdinal seen))
    attachChild oldComp oldSite Refl at = (ChildOf owner ** oldComp ** oldSite ** at)
