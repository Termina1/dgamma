module DGamma.CP5L3R36ResidentFullScan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R18ResidentBirth
import DGamma.CP5L3R36CursorPrefixScan
import DGamma.CP5L3R36JoinGenerationScan
import Decidable.Equality

%default total
%unbound_implicits off

||| Glue a resident birth's own post-insertion scan to the actual physical
||| prefix through that very insertion, not to an independently rescanned tape.
public export
0 l3r36ResidentFullScan :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {origin : L3R15Cursor nameEq keyEq ops end} ->
  {live : GenerationEnvironment Nat} -> {child, site, parent, parentSite, slot, tag : Nat} ->
  {component : Component Void (const Unit) Unit Void} ->
  (resident : L3R18ResidentBirth protocol origin live child site parent parentSite slot tag component) ->
  GenerationTraceScan nameEq Z [] (cutTape origin) (finalOrdinal resident) live
l3r36ResidentFullScan {nameEq} {live} resident =
  case l3r36CursorPrefixScan (L3R17PrefixNext (birthCursor (nativeBirth resident)) (nativePrefix (nativeBirth resident))) of
    (_ ** (split, earlier)) => replace {p = \tape => GenerationTraceScan nameEq Z [] tape (finalOrdinal resident) live}
      split (l3r36JoinGenerationScan earlier (stampScan resident))
