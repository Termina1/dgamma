module DGamma.R250SourceWindows

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250SourceTrace
import Data.Fin
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Four complete physical windows on the native source, in chronological
||| order. The unmoved parent body includes the admitted yielded birth, and
||| every other body is a single ordinary Finish.
public export
0 r250SourceWindows : (actor : Nat) -> Elem actor [0,3,1,2] ->
  LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq actor r250SourceTrace
r250SourceWindows Z member = MkLocatedOpenEpisodeBlock
  (r250Cut 3) (r250Cut 4) (r250Cut 6)
  (MoreTransitions (r250NativeEdge 0)
    (MoreTransitions (r250NativeEdge 1)
    (MoreTransitions (r250NativeEdge 2) NoTransitions)))
  (MkBeginStep Refl)
    (MoreTransitions (r250NativeEdge 4)
    (MoreTransitions (r250NativeEdge 5) NoTransitions))
  (InstalledStep (OInsert 3 (ChildOf 0) r45Child) OInsertTag Refl _ Refl
    (InstalledStep (LAdvance 0) LFinishTag Refl _ Refl (InstalledEnd Refl)))
  (ActorWithoutForcedRoots _
    (CoreYieldedRegistrationStep _ _ Refl (CoreLifecycleStep _ _ Refl Refl CoreLifecycleEnd)))
  (MoreTransitions (r250NativeEdge 6)
    (MoreTransitions (r250NativeEdge 7)
    (MoreTransitions (r250NativeEdge 8)
    (MoreTransitions (r250NativeEdge 9)
    (MoreTransitions (r250NativeEdge 10)
    (MoreTransitions (r250NativeEdge 11) NoTransitions))))))
  (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible) NoLifecycleByEnd)))
  (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible)
    (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible)
    (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible)
    (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible)
    (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible)
    (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible) NoLifecycleByEnd)))))) Refl Refl
r250SourceWindows (S (S (S Z))) member = MkLocatedOpenEpisodeBlock
  (r250Cut 6) (r250Cut 7) (r250Cut 8)
  (MoreTransitions (r250NativeEdge 0)
    (MoreTransitions (r250NativeEdge 1)
    (MoreTransitions (r250NativeEdge 2)
    (MoreTransitions (r250NativeEdge 3)
    (MoreTransitions (r250NativeEdge 4)
    (MoreTransitions (r250NativeEdge 5) NoTransitions))))))
  (MkBeginStep Refl)
    (MoreTransitions (r250NativeEdge 7) NoTransitions)
  (InstalledStep (LAdvance 3) LFinishTag Refl _ Refl (InstalledEnd Refl))
  (ActorWithoutForcedRoots _ (CoreLifecycleStep _ _ Refl Refl CoreLifecycleEnd))
  (MoreTransitions (r250NativeEdge 8)
    (MoreTransitions (r250NativeEdge 9)
    (MoreTransitions (r250NativeEdge 10)
    (MoreTransitions (r250NativeEdge 11) NoTransitions))))
  (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible) NoLifecycleByEnd))))))
  (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible)
    (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible)
    (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible)
    (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible) NoLifecycleByEnd)))) Refl Refl
r250SourceWindows (S Z) member = MkLocatedOpenEpisodeBlock
  (r250Cut 8) (r250Cut 9) (r250Cut 10)
  (MoreTransitions (r250NativeEdge 0)
    (MoreTransitions (r250NativeEdge 1)
    (MoreTransitions (r250NativeEdge 2)
    (MoreTransitions (r250NativeEdge 3)
    (MoreTransitions (r250NativeEdge 4)
    (MoreTransitions (r250NativeEdge 5)
    (MoreTransitions (r250NativeEdge 6)
    (MoreTransitions (r250NativeEdge 7) NoTransitions))))))))
  (MkBeginStep Refl)
    (MoreTransitions (r250NativeEdge 9) NoTransitions)
  (InstalledStep (LAdvance 1) LFinishTag Refl _ Refl (InstalledEnd Refl))
  (ActorWithoutForcedRoots _ (CoreLifecycleStep _ _ Refl Refl CoreLifecycleEnd))
  (MoreTransitions (r250NativeEdge 10)
    (MoreTransitions (r250NativeEdge 11) NoTransitions))
  (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible)
    (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible)
    (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible) NoLifecycleByEnd))))))))
  (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible)
    (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible) NoLifecycleByEnd)) Refl Refl
r250SourceWindows (S (S Z)) member = MkLocatedOpenEpisodeBlock
  (r250Cut 10) (r250Cut 11) (r250Cut 12)
  (MoreTransitions (r250NativeEdge 0)
    (MoreTransitions (r250NativeEdge 1)
    (MoreTransitions (r250NativeEdge 2)
    (MoreTransitions (r250NativeEdge 3)
    (MoreTransitions (r250NativeEdge 4)
    (MoreTransitions (r250NativeEdge 5)
    (MoreTransitions (r250NativeEdge 6)
    (MoreTransitions (r250NativeEdge 7)
    (MoreTransitions (r250NativeEdge 8)
    (MoreTransitions (r250NativeEdge 9) NoTransitions))))))))))
  (MkBeginStep Refl)
    (MoreTransitions (r250NativeEdge 11) NoTransitions)
  (InstalledStep (LAdvance 2) LFinishTag Refl _ Refl (InstalledEnd Refl))
  (ActorWithoutForcedRoots _ (CoreLifecycleStep _ _ Refl Refl CoreLifecycleEnd))
  NoTransitions
  (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible)
    (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible)
    (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible)
    (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible)
    (NoLifecycleByStep _ _ (\life, owner => case owner of Refl impossible) NoLifecycleByEnd))))))))))
  NoLifecycleByEnd Refl Refl
r250SourceWindows (S (S (S (S farther)))) member = case member of
  Here impossible
  There Here impossible
  There (There Here) impossible
  There (There (There Here)) impossible
  There (There (There (There absent))) => absurd absent
