module DGamma.CP5L3R18ResidentBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R17LiveTail
import Decidable.Equality

%default total
%unbound_implicits off

||| Origin-to-current provenance, including births that the closing scan
||| discarded. Scan and uninterrupted registry frame start at the very same
||| checked Insert's successor. There is no cross-endpoint condition here.
public export
record L3R18ResidentBirth
  {nameEq : DecEq Nat} {keyEq : DecEq Void}
  {ops : List (Action Nat Void (const Unit) Unit Void)}
  {end : SystemState Nat Void (const Unit) Unit Void}
  (protocol : RegistrationProtocol Void (const Unit) Unit Void)
  (origin : L3R15Cursor nameEq keyEq ops end)
  (finalLive : GenerationEnvironment Nat)
  (child, site, parent, parentSite, slot, tag : Nat)
  (component : Component Void (const Unit) Unit Void) where
  constructor MkL3R18ResidentBirth
  nativeBirth : L3R17GeneratedBirth protocol origin child site parent parentSite slot tag component
  finalOrdinal : Nat
  0 stampScan : GenerationTraceScan nameEq (S site)
    (advanceGenerationEnvironment @{nameEq} site (OInsert child (ChildOf parent) component)
      (birthSourceLive nativeBirth))
    (cutTape (l3r15PopCursor (birthCursor nativeBirth))) finalOrdinal finalLive
  0 sameStamp : lookupCurrentGeneration @{nameEq} child finalLive =
    Just (MkRegistrationGeneration child site)
  0 unbroken : L3R17LiveTail nameEq child (cutTape (l3r15PopCursor (birthCursor nativeBirth)))
