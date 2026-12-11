module DGamma.R228R182Capital

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP3Support
import DGamma.CP4Support
import DGamma.CP4SupportSolution
import DGamma.CP4SupportQuiescence
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorEndpoint
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Metatheory
import DGamma.Unified
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R39RelationalMapAlgebraPositive
import DGamma.R228R182State
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Every effect state at the actual empty key/Unit type has identical ambient and table observations.
public export
0 restoredEmptyWorldRelated : (left, right : EffectState Nat R45Key R45Value Unit) -> EffectStateRelated r45KeyEq left right
restoredEmptyWorldRelated (MkEffectState () leftTables) (MkEffectState () rightTables) =
  MkEffectStateRelated Refl (\selected => trans (emptyTableRows (leftTables selected)) (sym (emptyTableRows (rightTables selected))))
  where
    0 emptyTableRows : (context : CoeffectContext R45Key R45Value) -> bindings context = []
    emptyTableRows (MkCoeffectContext [] unique) = Refl
    emptyTableRows (MkCoeffectContext (Bind key value :: rest) unique) = case key of _ impossible
