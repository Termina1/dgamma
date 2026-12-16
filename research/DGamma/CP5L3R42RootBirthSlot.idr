module DGamma.CP5L3R42RootBirthSlot

%default total
%unbound_implicits off

||| One live birth slot shared in external order, with two independently
||| counted physical birth sites. Sites are zero-based, like the native
||| registration ordinals. The retired bit is carried next to this payload.
public export
record L3R42RootBirthSlot (component : Type) where
  constructor MkL3R42RootBirthSlot
  rootExternalBirthSlot : Nat
  rootLeftBirthSite : Nat
  rootRightBirthSite : Nat
  rootBirthComponent : component
