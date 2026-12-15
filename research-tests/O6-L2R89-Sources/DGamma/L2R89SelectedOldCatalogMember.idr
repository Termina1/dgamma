module DGamma.L2R89SelectedOldCatalogMember

import Data.DPair
import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R5RootCatalog
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R74CatalogMemberAtJoin
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R88PacketCatalogSplices

%default total
%unbound_implicits off

||| The selected row is the actual original catalog entry at the splice,
||| not an arbitrary query at the same ordinal or a name-based lookup.
export
0 selectedOldCatalogMember :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  Elem (MkRootCatalogEntry (transitionCount (passagePrefix (reachedPassage actual)) + 5)
    (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)))
    (scanRootCatalog 0 (originalMacroTrail actual))
selectedOldCatalogMember actual = case catalogMemberAtJoin prior later moved of
  (member ** _) => replace {p = Elem moved} (sym (fst (packetCatalogSplices actual))) member
  where
    0 cut : Nat
    cut = transitionCount (passagePrefix (reachedPassage actual))

    0 prior : List (RootCatalogEntry Nat Bool Unit String (\_ => Unit))
    prior = scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual))

    0 later : List (RootCatalogEntry Nat Bool Unit String (\_ => Unit))
    later = scanRootCatalog (S (cut + 5)) (passageNewSuffixTrail (reachedPassage actual))

    0 moved : RootCatalogEntry Nat Bool Unit String (\_ => Unit)
    moved = MkRootCatalogEntry (cut + 5) (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual))
