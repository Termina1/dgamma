module DGamma.R251ParentEpisode

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R251SerialEpisode
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The parent opens at cut 3, yields the actual Child3 insertion, and
||| finishes at cut 6. The birth stays within the installed parent body.
public export
0 r251ParentEpisode : R251SerialEpisode Nat R45Key Unit String R45Value r45NameEq r45KeyEq 0 (r250Cut 3)
r251ParentEpisode = R251Episode (r250Cut 4) (r250Cut 6) (MkBeginStep Refl)
  (MoreTransitions (r250NativeEdge 4) (MoreTransitions (r250NativeEdge 5) NoTransitions))
  (InstalledStep (OInsert 3 (ChildOf 0) r45Child) OInsertTag Refl _ Refl
    (InstalledStep (LAdvance 0) LFinishTag Refl NoTransitions Refl (InstalledEnd Refl)))
  (ActorWithoutForcedRoots _
    (CoreYieldedRegistrationStep _ _ Refl (CoreLifecycleStep _ _ Refl Refl CoreLifecycleEnd)))
