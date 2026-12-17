module DGamma.R250NativeEdges

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native cuts 0–12 connected only by the checked evaluator, including
||| the real ChildOf 0 birth and both ordinary no-child root episodes.
public export
0 r250NativeEdge : (position : Fin 12) ->
  Transition (r250Cut (finToNat position)) (r250Cut (S (finToNat position)))
r250NativeEdge FZ = r45ParentInsert
r250NativeEdge (FS FZ) = Fired r45NameEq r45KeyEq (OInsert 1 Root r45Child) OInsertTag Refl
r250NativeEdge (FS (FS FZ)) = Fired r45NameEq r45KeyEq (OInsert 2 Root r45Child) OInsertTag Refl
r250NativeEdge (FS (FS (FS FZ))) = Fired r45NameEq r45KeyEq (LBegin 0) LBeginTag Refl
r250NativeEdge (FS (FS (FS (FS FZ)))) = Fired r45NameEq r45KeyEq (OInsert 3 (ChildOf 0) r45Child) OInsertTag Refl
r250NativeEdge (FS (FS (FS (FS (FS FZ))))) = Fired r45NameEq r45KeyEq (LAdvance 0) LFinishTag Refl
r250NativeEdge (FS (FS (FS (FS (FS (FS FZ)))))) = Fired r45NameEq r45KeyEq (LBegin 3) LBeginTag Refl
r250NativeEdge (FS (FS (FS (FS (FS (FS (FS FZ))))))) = Fired r45NameEq r45KeyEq (LAdvance 3) LFinishTag Refl
r250NativeEdge (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))) = Fired r45NameEq r45KeyEq (LBegin 1) LBeginTag Refl
r250NativeEdge (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) = Fired r45NameEq r45KeyEq (LAdvance 1) LFinishTag Refl
r250NativeEdge (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) = Fired r45NameEq r45KeyEq (LBegin 2) LBeginTag Refl
r250NativeEdge (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) = Fired r45NameEq r45KeyEq (LAdvance 2) LFinishTag Refl
