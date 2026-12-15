module DGamma.CP5L3R13ScanOrdinal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 l3r13ScanOrdinal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} ->
  {nameEq : DecEq name} -> {start, finalSite : Nat} ->
  {live, finalLive : GenerationEnvironment name} -> {tape : Transitions first end} ->
  GenerationTraceScan nameEq start live tape finalSite finalLive ->
  finalSite = start + transitionCount tape
l3r13ScanOrdinal {start} GenerationTraceScanEnd = sym (plusZeroRightNeutral start)
l3r13ScanOrdinal {start} (GenerationTraceScanStep step rest scan) =
  trans (l3r13ScanOrdinal scan) (plusSuccRightSucc start (transitionCount rest))
