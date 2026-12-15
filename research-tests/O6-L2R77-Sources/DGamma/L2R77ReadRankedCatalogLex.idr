module DGamma.L2R77ReadRankedCatalogLex

import Data.List
import Data.Nat
import Data.Vect
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R18PhaseLexMove
import DGamma.L2R74NativeCatalogLex
import DGamma.L2R74ProjectRows
import DGamma.L2R76ProjectRowsList
import DGamma.L2R77CheckRankLex
import DGamma.L2R77ForgetRankLex
import DGamma.L2R77RankLexRefusal
import DGamma.L2R77RankedNativeLex
import DGamma.L2R77RootLexAtRank

%default total
%unbound_implicits off

||| Compare the full native root orders and check the same explicit rank
||| in their two actual distance vectors. The caller must track where the
||| moved occurrence falls; this function never selects by raw name.
export
readRankedCatalogLex : {key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq Nat) -> (ke : DecEq key) ->
  {first, oldEnd, newEnd : SystemState Nat key value world error} ->
  {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat key world error value new) ->
  (selected, rank : Nat) -> Either RankLexRefusal (RankedNativeLex ne ke left right selected rank)
readRankedCatalogLex {key} {world} {error} {value} ne ke left right selected rank =
  assess (scanRootCatalog 0 left) (scanRootCatalog 0 right) Refl Refl
  where
    0 vectorTransport : {m, n : Nat} -> (0 eq : m = n) -> (coords : Vect m Nat) ->
      toList (replace {p = \k => Vect k Nat} eq coords) = toList coords
    vectorTransport Refl coords = Refl

    assess : (ls, rs : List (RootCatalogEntry Nat key world error value)) ->
      (0 lp : ls = scanRootCatalog 0 left) -> (0 rp : rs = scanRootCatalog 0 right) ->
      Either RankLexRefusal (RankedNativeLex ne ke left right selected rank)
    assess ls rs lp rp = case decEq @{the (DecEq (List Nat)) %search} (map catalogRoot ls) (map catalogRoot rs) of
      No _ => Left CatalogOrdersDiffer
      Yes same => aligned ls rs lp rp same
      where
        aligned : (xs, ys : List (RootCatalogEntry Nat key world error value)) ->
          (0 xp : xs = scanRootCatalog 0 left) -> (0 yp : ys = scanRootCatalog 0 right) ->
          (0 order : map catalogRoot xs = map catalogRoot ys) -> Either RankLexRefusal (RankedNativeLex ne ke left right selected rank)
        aligned xs ys xp yp order = finish (replace {p = \k => Vect k Nat} lengths (projectRows (\row => rootDistance ne ke right (catalogOrdinal row)) ys))
          (trans (vectorTransport lengths (projectRows (\row => rootDistance ne ke right (catalogOrdinal row)) ys))
            (trans (projectRowsList (\row => rootDistance ne ke right (catalogOrdinal row)) ys) (cong (map (\row => rootDistance ne ke right (catalogOrdinal row))) yp)))
          where
            0 lengths : length ys = length xs
            lengths = trans (sym (lengthMap {f = catalogRoot} ys))
              (trans (sym (cong length order)) (lengthMap {f = catalogRoot} xs))

            finish : (newCoordinates : Vect (length xs) Nat) ->
              (0 values : toList newCoordinates = map (\row => rootDistance ne ke right (catalogOrdinal row)) (scanRootCatalog 0 right)) ->
              Either RankLexRefusal (RankedNativeLex ne ke left right selected rank)
            finish newCoordinates values = case checkRankLex ne rank selected (projectRows catalogRoot xs)
              newCoordinates (projectRows (\row => rootDistance ne ke left (catalogOrdinal row)) xs) of
              Left rejected => Left rejected
              Right progress => Right (MkRankedNativeLex (MkNativeCatalogLex (length xs) (projectRows catalogRoot xs) (projectRows (\row => rootDistance ne ke left (catalogOrdinal row)) xs)
                newCoordinates
                (trans (projectRowsList catalogRoot xs) (cong (map catalogRoot) xp))
                (trans (projectRowsList catalogRoot xs) (trans order (cong (map catalogRoot) yp)))
                (trans (projectRowsList (\row => rootDistance ne ke left (catalogOrdinal row)) xs) (cong (map (\row => rootDistance ne ke left (catalogOrdinal row))) xp)) values (forgetRankLex progress)) progress)
