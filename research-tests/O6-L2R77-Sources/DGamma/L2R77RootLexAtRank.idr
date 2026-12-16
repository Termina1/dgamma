module DGamma.L2R77RootLexAtRank

import Data.Nat
import Data.Vect

%default total
%unbound_implicits off

||| Position-indexed refinement: repeated names do not identify positions.
||| Every earlier distance is equal and the distance at rank is strict.
public export
data RootLexAtRank : {name : Type} -> {n : Nat} -> Nat ->
  Vect n name -> name -> Vect n Nat -> Vect n Nat -> Type where
  RankHere : {name : Type} -> {n : Nat} -> {root : name} -> {roots : Vect n name} ->
    {small, large : Nat} -> {newer, older : Vect n Nat} ->
    LT small large -> RootLexAtRank 0 (root :: roots) root (small :: newer) (large :: older)
  RankPast : {name : Type} -> {n : Nat} -> {root, prior : name} -> {roots : Vect n name} ->
    {rank, same : Nat} -> {newer, older : Vect n Nat} ->
    RootLexAtRank rank roots root newer older ->
    RootLexAtRank (S rank) (prior :: roots) root (same :: newer) (same :: older)
