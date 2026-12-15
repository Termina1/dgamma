module DGamma.CP5L3R18BirthCandidate

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R18NativeBirthPath
import Decidable.Equality

%default total
%unbound_implicits off

||| Executable candidate coordinates with erased actual ancestry. The pool
||| is finite and caller-supplied; this does not certify complete discovery
||| or that the candidate is still resident.
public export
record L3R18BirthCandidate
  {nameEq : DecEq Nat} {keyEq : DecEq Void}
  {ops : List (Action Nat Void (const Unit) Unit Void)}
  {end : SystemState Nat Void (const Unit) Unit Void}
  (protocol : RegistrationProtocol Void (const Unit) Unit Void)
  (origin : L3R15Cursor nameEq keyEq ops end) where
  constructor MkL3R18BirthCandidate
  actor : Nat
  birthSite : Nat
  externalRoot : Nat
  externalSlot : Nat
  localAncestry : List (Nat, Nat, Nat, Nat, Nat)
  0 component : Component Void (const Unit) Unit Void
  0 born : L3R17Birth protocol origin actor birthSite component
  0 path : L3R18NativeBirthPath born externalRoot externalSlot localAncestry
