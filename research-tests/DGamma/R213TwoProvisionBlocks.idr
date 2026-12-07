module DGamma.R213TwoProvisionBlocks

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The selected block owns the native opening, the physical core-plus-tail,
||| installedness to its end, and all outside-lifecycle exclusions.
public export
0 r213PairLeftBlock : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 4 (licensedTrace r213PairPlan)
r213PairLeftBlock = MkLocatedOpenEpisodeBlock (r213PairCut 2) (r213PairCut 3) (r213PairCut 10)
  (licensedTrace r213PairPrefix) (MkBeginStep Refl) (appendTransitions (licensedTrace r213PairLeftCore) (licensedTrace r213PairLeftTail))
  (InstalledStep (OInsert 5 (ChildOf 4) providerComponent) OInsertTag Refl _ Refl
    (InstalledStep (ORetire 5) ORetireTag Refl _ Refl
    (InstalledStep (LAdvance 4) LFinishTag Refl _ Refl
    (InstalledStep (ORemove 5) ORemoveTag Refl _ Refl
    (InstalledStep (OInsert 6 Root providerComponent) OInsertTag Refl _ Refl
    (InstalledStep (ORetire 6) ORetireTag Refl _ Refl
    (InstalledStep (ORemove 6) ORemoveTag Refl _ Refl
    (InstalledEnd Refl))))))))
  (ActorWithForcedRoots (licensedTrace r213PairLeftCore) (fst r213PairLeftGrammar) (licensedTrace r213PairLeftTail) (snd r213PairLeftGrammar))
  (MoreTransitions (Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (LBegin 0) LBeginTag Refl) (appendTransitions (licensedTrace r213PairRightCore) (licensedTrace r213PairRightTail)))
  (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    NoLifecycleByEnd))
  (NoLifecycleByStep _ _ (\life, same => case same of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life, same => case same of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    NoLifecycleByEnd)))))))) Refl Refl

||| The selected block owns the native opening, the physical core-plus-tail,
||| installedness to its end, and all outside-lifecycle exclusions.
public export
0 r213PairRightBlock : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 (licensedTrace r213PairPlan)
r213PairRightBlock = MkLocatedOpenEpisodeBlock (r213PairCut 10) (r213PairCut 11) (r213PairCut 18)
  (appendTransitions (licensedTrace r213PairPrefix) (MoreTransitions (Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (LBegin 4) LBeginTag Refl) (appendTransitions (licensedTrace r213PairLeftCore) (licensedTrace r213PairLeftTail)))) (MkBeginStep Refl) (appendTransitions (licensedTrace r213PairRightCore) (licensedTrace r213PairRightTail))
  (InstalledStep (OInsert 1 (ChildOf 0) providerComponent) OInsertTag Refl _ Refl
    (InstalledStep (ORetire 1) ORetireTag Refl _ Refl
    (InstalledStep (LAdvance 0) LFinishTag Refl _ Refl
    (InstalledStep (ORemove 1) ORemoveTag Refl _ Refl
    (InstalledStep (OInsert 2 Root providerComponent) OInsertTag Refl _ Refl
    (InstalledStep (ORetire 2) ORetireTag Refl _ Refl
    (InstalledStep (ORemove 2) ORemoveTag Refl _ Refl
    (InstalledEnd Refl))))))))
  (ActorWithForcedRoots (licensedTrace r213PairRightCore) (fst r213PairRightGrammar) (licensedTrace r213PairRightTail) (snd r213PairRightGrammar))
  NoTransitions
  (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life, same => case same of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life, same => case same of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    NoLifecycleByEnd))))))))))
  NoLifecycleByEnd Refl Refl
