module DGamma.CP5L3R36JoinGenerationScan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Glue physical generation scans whose intermediate ordinal and live
||| environment are literally the same. This small standalone form keeps
||| the resident reader independent of the heavy deletion closure.
public export
0 l3r36JoinGenerationScan :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {first, middle, end : SystemState name key value world error} ->
  {start, site, last : Nat} -> {live, middleLive, finalLive : GenerationEnvironment name} ->
  {prior : Transitions first middle} -> {rest : Transitions middle end} ->
  GenerationTraceScan nameEq start live prior site middleLive ->
  GenerationTraceScan nameEq site middleLive rest last finalLive ->
  GenerationTraceScan nameEq start live (appendTransitions prior rest) last finalLive
l3r36JoinGenerationScan GenerationTraceScanEnd later = later
l3r36JoinGenerationScan (GenerationTraceScanStep edge _ earlier) later =
  GenerationTraceScanStep edge _ (l3r36JoinGenerationScan earlier later)
