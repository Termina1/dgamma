module DGamma.L2R18PhaseLexMove

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R5Extensional
import DGamma.L2R6Phase
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R10PhaseScan
import DGamma.L2R17LexMeasure
import DGamma.L2R18NativePassage
import Data.List
import Data.List.Elem
import Data.Nat
import Data.Vect
import Decidable.Equality

%default total
%unbound_implicits off

||| Inner progress is strict at the actual selected root. The outer descent
||| can skip a prior root only if its coordinate stays exactly unchanged.
||| Later coordinates need not decrease. This is not an accessibility proof.
public export
data RootLexProgress : {name : Type} -> {count : Nat} ->
  Vect count name -> name -> Vect count Nat -> Vect count Nat -> Type where
  RootLexAt : {name : Type} -> {count : Nat} -> {root : name} -> {roots : Vect count name} ->
    {smaller, larger : Nat} -> {newer, older : Vect count Nat} ->
    LT smaller larger -> RootLexProgress (root :: roots) root (smaller :: newer) (larger :: older)
  RootLexPast : {name : Type} -> {count : Nat} -> {root, prior : name} -> {roots : Vect count name} ->
    {coordinate : Nat} -> {newer, older : Vect count Nat} ->
    RootLexProgress roots root newer older ->
    RootLexProgress (prior :: roots) root (coordinate :: newer) (coordinate :: older)
