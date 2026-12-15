module DGamma.L2R82RankFromCatalogSplice

import Data.List
import Data.List.Elem
import Data.Nat
import Data.Vect
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R74NativeCatalogLex
import DGamma.L2R74ProjectRows
import DGamma.L2R77RankedNativeLex
import DGamma.L2R77RootLexAtRank
import DGamma.L2R77ForgetRankLex
import DGamma.L2R82PrefixRankLex
import DGamma.L2R82CatalogVectorSplice

%default total
%unbound_implicits off

||| Build the rank witness from actual split equations and coordinate
||| laws. The suffix contributes aligned payloads, not an assumption
||| of equal suffix distances. Neither rank reader is called.
export
0 rankFromCatalogSplice : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, oldEnd, newEnd : SystemState name key value world error} ->
  {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (prior, later : List (RootCatalogEntry name key world error value)) ->
  (root : name) -> (comp : Component key value world error) -> (late, early : Nat) ->
  (0 oldExact : scanRootCatalog 0 left = prior ++ MkRootCatalogEntry late root comp :: later) ->
  (0 newExact : scanRootCatalog 0 right = prior ++ MkRootCatalogEntry early root comp :: later) ->
  (0 earlier : (entry : RootCatalogEntry name key world error value) -> (0 member : Elem entry prior) ->
    rootDistance ne ke left (catalogOrdinal entry) = rootDistance ne ke right (catalogOrdinal entry)) ->
  (0 strict : LT (rootDistance ne ke right early) (rootDistance ne ke left late)) ->
  RankedNativeLex ne ke left right root (length prior)
rankFromCatalogSplice {name} {key} {world} {error} {value} ne ke left right prior later root comp late early oldExact newExact earlier strict =
  MkRankedNativeLex (MkNativeCatalogLex (length prior + S (length later)) names oldValues newValues
    (trans (catalogVectorSplice catalogRoot catalogRoot prior lateRow later (\_,_ => Refl)) (sym (cong (map catalogRoot) oldExact)))
    (trans (catalogVectorSplice catalogRoot catalogRoot prior earlyRow later (\_,_ => Refl)) (sym (cong (map catalogRoot) newExact)))
    (trans (catalogVectorSplice oldRead oldRead prior lateRow later (\_,_ => Refl)) (sym (cong (map oldRead) oldExact)))
    (trans (catalogVectorSplice oldRead newRead prior earlyRow later earlier) (sym (cong (map newRead) newExact)))
    (forgetRankLex progress)) progress
  where
    lateRow : RootCatalogEntry name key world error value
    lateRow = MkRootCatalogEntry late root comp

    earlyRow : RootCatalogEntry name key world error value
    earlyRow = MkRootCatalogEntry early root comp

    oldRead : RootCatalogEntry name key world error value -> Nat
    oldRead row = rootDistance ne ke left (catalogOrdinal row)

    newRead : RootCatalogEntry name key world error value -> Nat
    newRead row = rootDistance ne ke right (catalogOrdinal row)

    names : Vect (length prior + S (length later)) name
    names = projectRows catalogRoot prior ++ (root :: projectRows catalogRoot later)

    oldValues : Vect (length prior + S (length later)) Nat
    oldValues = projectRows oldRead prior ++ (oldRead lateRow :: projectRows oldRead later)

    newValues : Vect (length prior + S (length later)) Nat
    newValues = projectRows oldRead prior ++ (newRead earlyRow :: projectRows newRead later)

    0 progress : RootLexAtRank (length prior) names root newValues oldValues
    progress = prefixRankLex (projectRows catalogRoot prior) (projectRows oldRead prior) (RankHere strict)
