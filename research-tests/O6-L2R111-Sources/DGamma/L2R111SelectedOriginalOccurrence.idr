module DGamma.L2R111SelectedOriginalOccurrence

import Data.DPair
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R61PrependLocatedActionCount
import DGamma.L2R72PhysicalCut
import DGamma.L2R108ReachedCore
import DGamma.L2R109OriginalAtCut
import DGamma.L2R109WholeRelocation
import DGamma.L2R110CertifiedWholeRelocation
import DGamma.L2R111CertifiedPayloadWhole

%default total
%unbound_implicits off

||| Lift the selected head sealed at construction. Keep its transition;
||| neither scan for another Child nor reconstruct an insertion action.
export
0 selectedOriginalOccurrence : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} ->
  {owner, child, root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) ->
  {0 beforeBirth : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)} ->
  {0 orig : DGamma.CP3.AvailabilityTrace name key world error value tape} ->
  (result : CertifiedPayloadWhole ne ke initialName initialKey owner child root moving birth cut beforeBirth orig) ->
  (site : LocatedActionOccurrence (OInsert child (ChildOf owner) (selectedChild (movedCore (relocation (certificate result))))) tape **
    locatedActionOrdinal site = k)
selectedOriginalOccurrence {name} {key} {world} {error} {value} {z} {child} {owner} birth {k} cut result =
  case certifiedOriginalHead result of
    (localSite ** localZero) =>
      case extend localSite afterPacket of
        (extended ** afterCount) => case prependLocatedActionCount (cutPrefix cut) extended of
          (lifted ** beforeCount) => place lifted (trans beforeCount
            (trans (cong (transitionCount (cutPrefix cut) +) (trans afterCount localZero))
              (trans (plusZeroRightNeutral (transitionCount (cutPrefix cut))) (cutCount cut))))
  where
    0 afterPacket : Transitions (actionBeforeState birth) z
    afterPacket = MoreTransitions (locatedTransition birth) (afterActionOccurrence birth)

    0 action : Action name key value world error
    action = OInsert child (ChildOf owner) (selectedChild (movedCore (relocation (certificate result))))

    0 extend : (site : LocatedActionOccurrence action (cutSuffix cut)) -> (tail : Transitions (actionBeforeState birth) z) ->
      (later : LocatedActionOccurrence action (appendTransitions (cutSuffix cut) tail) **
        locatedActionOrdinal later = locatedActionOrdinal site)
    extend (MkLocatedActionOccurrence start after past edge rest label split) tail =
      (MkLocatedActionOccurrence start after past edge (appendTransitions rest tail) label
        (trans (sym (appendTransitionsAssociative past (MoreTransitions edge rest) tail))
          (cong (\segment => appendTransitions segment tail) split)) ** Refl)

    0 place : (occ : LocatedActionOccurrence action (appendTransitions (cutPrefix cut) (appendTransitions (cutSuffix cut) afterPacket))) ->
      (0 atCut : locatedActionOrdinal occ = k) ->
      (site : LocatedActionOccurrence action tape ** locatedActionOrdinal site = k)
    place occ atCut = replace {p = \run => (site : LocatedActionOccurrence action run ** locatedActionOrdinal site = k)}
      (originalAtCut birth cut) (occ ** atCut)
