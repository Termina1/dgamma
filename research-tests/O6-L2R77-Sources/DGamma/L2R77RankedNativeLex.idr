module DGamma.L2R77RankedNativeLex

import Data.Vect
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R74NativeCatalogLex
import DGamma.L2R77RootLexAtRank

%default total
%unbound_implicits off

||| The pinned catalog coordinates have a second, stronger certificate:
||| their descent is at this rank, not just at a row bearing this name.
public export
record RankedNativeLex {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key)
  {first, oldEnd, newEnd : SystemState name key value world error}
  {old : Transitions first oldEnd} {new : Transitions first newEnd}
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old)
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new)
  (root : name) (rank : Nat) where
  constructor MkRankedNativeLex
  nativeLex : NativeCatalogLex ne ke left right root
  0 exactRankLex : RootLexAtRank rank (lexOrder nativeLex) root (lexNew nativeLex) (lexOld nativeLex)
