module DGamma.CP5L3R18NativeBirthPath

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R12RawDiscardIndex
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R17ExternalBirth
import DGamma.CP5L3R17GeneratedBirth
import Decidable.Equality

%default total
%unbound_implicits off

||| A finite leaf-to-root fingerprint with provenance: (root, external
||| slot) and edges (program slot, yield tag, parent raw, parent birth,
||| parent Begin). Each activation coordinate is local to this tape. Use
||| only the activation readout of the raw prefix scanner; its discard
||| convention proves neither closing classification nor A9 eligibility.
public export
data L3R18NativeBirthPath :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {origin : L3R15Cursor nameEq keyEq ops end} ->
  {actor, site : Nat} -> {component : Component Void (const Unit) Unit Void} ->
  L3R17Birth protocol origin actor site component -> Nat -> Nat -> List (Nat, Nat, Nat, Nat, Nat) -> Type where
  L3R18PathExternal :
    {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
    {ops : List (Action Nat Void (const Unit) Unit Void)} ->
    {end : SystemState Nat Void (const Unit) Unit Void} ->
    {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
    {origin : L3R15Cursor nameEq keyEq ops end} ->
    {root, site, externalSlot : Nat} -> {component : Component Void (const Unit) Unit Void} ->
    (external : L3R17ExternalBirth origin root site externalSlot component) ->
    L3R18NativeBirthPath (L3R17BornExternal {protocol} external) root externalSlot []
  L3R18PathGenerated :
    {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
    {ops : List (Action Nat Void (const Unit) Unit Void)} ->
    {end : SystemState Nat Void (const Unit) Unit Void} ->
    {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
    {origin : L3R15Cursor nameEq keyEq ops end} ->
    {actor, site, parent, parentSite, slot, tag, opening, root, externalSlot : Nat} ->
    {component : Component Void (const Unit) Unit Void} ->
    {ancestry : List (Nat, Nat, Nat, Nat, Nat)} ->
    (born : L3R17GeneratedBirth protocol origin actor site parent parentSite slot tag component) ->
    {parentBorn : L3R17Birth protocol origin parent parentSite (fiberComponent (parentFiberAtYield (birthYield born)))} ->
    (0 activation : eventParentActivation (registrationEventAt @{nameEq} site
      (l3r12RawDiscardIndex nameEq site 0 emptyRegistrationIndex ops) actor parent component) =
      Just (MkRegistrationActivation (MkRegistrationGeneration parent parentSite) opening)) ->
    (0 parentPath : L3R18NativeBirthPath parentBorn root externalSlot ancestry) ->
    L3R18NativeBirthPath (L3R17BornGenerated born) root externalSlot
      ((slot, tag, parent, parentSite, opening) :: ancestry)
