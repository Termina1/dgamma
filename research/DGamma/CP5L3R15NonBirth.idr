module DGamma.CP5L3R15NonBirth

import DGamma.Calculus

%default total
%unbound_implicits off

||| Closed syntactic fragment with no registration birth. This only
||| licenses the CP3 unit premise; it does not assert progress or no recovery.
public export
data L3R15NonBirth : Action Nat Void (const Unit) Unit Void -> Type where
  PlainRetire : {actor : Nat} -> L3R15NonBirth (ORetire actor)
  PlainRemove : {actor : Nat} -> L3R15NonBirth (ORemove actor)
  PlainBegin : {actor : Nat} -> L3R15NonBirth (LBegin actor)
  PlainAdvance : {actor : Nat} -> L3R15NonBirth (LAdvance actor)
  PlainDivert : {actor : Nat} -> L3R15NonBirth (LDivert actor)
  PlainLeave : {actor : Nat} -> L3R15NonBirth (LLeave actor)
  PlainUnload : {actor : Nat} -> L3R15NonBirth (LUnload actor)
