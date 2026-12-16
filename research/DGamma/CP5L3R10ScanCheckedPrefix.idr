module DGamma.CP5L3R10ScanCheckedPrefix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import Decidable.Equality

%default total
%unbound_implicits off

||| Native birth scan of one already split, dictionary-aligned prefix. The
||| endpoint environment is indexed by the very same checked transitions.
public export
0 l3r10ScanCheckedPrefix :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} -> {tape : Transitions first end} ->
  (start : Nat) -> (live : GenerationEnvironment Nat) -> L3R7CheckedWord nameEq keyEq word tape ->
  (finalOrdinal : Nat ** finalLive : GenerationEnvironment Nat **
    GenerationTraceScan nameEq start live tape finalOrdinal finalLive)
l3r10ScanCheckedPrefix start live L3R7CheckedEnd = (start ** live ** GenerationTraceScanEnd)
l3r10ScanCheckedPrefix {nameEq} {keyEq} start live
  (L3R7CheckedNext action tag checked actions tail checkedTail) =
  case l3r10ScanCheckedPrefix (S start) (advanceGenerationEnvironment @{nameEq} start action live) checkedTail of
    (finalOrdinal ** (finalLive ** scanned)) =>
      (finalOrdinal ** finalLive ** GenerationTraceScanStep (Fired nameEq keyEq action tag checked) tail scanned)
