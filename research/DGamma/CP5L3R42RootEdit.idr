module DGamma.CP5L3R42RootEdit

%default total
%unbound_implicits off

||| Edits to a single raw key's root projection. Fresh carries only the new
||| component, so applying it never inherits an earlier incarnation's bits.
public export
data L3R42RootEdit : Type -> Type where
  KeepRoot : {component : Type} -> L3R42RootEdit component
  InsertRoot : {component : Type} -> component -> L3R42RootEdit component
  RetireRoot : {component : Type} -> L3R42RootEdit component
  RemoveRoot : {component : Type} -> L3R42RootEdit component
