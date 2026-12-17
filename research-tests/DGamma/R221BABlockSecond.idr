module DGamma.R221BABlockSecond

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R221BABlockShape
import DGamma.Core
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213ProvisionSource
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The actual BA block for actor 4, at physical opening cut 10.
||| Every segment below is extracted from the returned licensed BA trace.
public export
0 r221BABlock4 : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 4 (licensedTrace (snd r220BAPlan))
r221BABlock4 = MkLocatedOpenEpisodeBlock (cut 10) (cut 11) (cut 18)
  (fst (snd (split 10))) (MkBeginStep Refl) (appendTransitions core forcedTail)
  (InstalledStep (OInsert 5 (ChildOf 4) providerComponent) OInsertTag Refl _ Refl
    (InstalledStep (ORetire 5) ORetireTag Refl _ Refl
    (InstalledStep (LAdvance 4) LFinishTag Refl _ Refl
    (InstalledStep (ORemove 5) ORemoveTag Refl _ Refl
    (InstalledStep (OInsert 2 Root providerComponent) OInsertTag Refl _ Refl
    (InstalledStep (ORetire 2) ORetireTag Refl _ Refl
    (InstalledStep (ORemove 2) ORemoveTag Refl _ Refl
    (InstalledEnd Refl))))))))
  (ActorWithForcedRoots core grammar forcedTail attachments)
  (suffixFrom 18)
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
  NoLifecycleByEnd
  Refl Refl
  where
    0 split : (position : Nat) -> (middle : SystemState Nat ToyKey ToyValue ToyRuntime String **
      front : Transitions (r213PairCut 0) middle ** back : Transitions middle (fst r220BAPlan) **
      appendTransitions front back = (licensedTrace (snd r220BAPlan)))
    split position = r221SplitNative position (licensedTrace (snd r220BAPlan))

    0 cut : Nat -> SystemState Nat ToyKey ToyValue ToyRuntime String
    cut position = fst (split position)

    0 suffixFrom : (position : Nat) -> Transitions (cut position) (fst r220BAPlan)
    suffixFrom position = fst (snd (snd (split position)))

    0 core : Transitions (cut 11) (cut 15)
    core = fst (snd (r221SplitNative 4 (suffixFrom 11)))

    0 forcedTail : Transitions (cut 15) (cut 18)
    forcedTail = fst (snd (r221SplitNative 3 (suffixFrom 15)))

    0 grammar : ActorLifecycleCore (the (DecEq Nat) %search) 4 core
    grammar = CoreYieldedRegistrationStep _ _ Refl
      (CoreChildRetireStep _ _ 5 (freshFiber providerComponent (ChildOf 4)) Refl Refl Refl
        (CoreLifecycleStep _ _ Refl Refl
          (CoreChildRemoveStep _ _ 5 (retireFiber (freshFiber providerComponent (ChildOf 4))) Refl Refl Refl CoreLifecycleEnd)))

    0 release : AttachedRelease Nat ToyKey ToyRuntime String ToyValue
      (the (DecEq Nat) %search) 4 core providerComponent
    release = MkAttachedRelease 5 (retireFiber (freshFiber providerComponent (ChildOf 4)))
      (MkLocatedActionOccurrence (cut 14) (cut 15)
        (fst (snd (r221SplitNative 3 core)))
        (Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (ORemove 5) ORemoveTag Refl) NoTransitions Refl Refl)
      Refl Refl ServiceA Here Here

    0 attachments : OrderedForcedRootBundle (the (DecEq Nat) %search) 4 core [] forcedTail
    attachments = ForcedBundleInsert 2 providerComponent _ _ Refl (KeyReleased release)
      (ForcedBundleRetire 2 (freshFiber providerComponent Root) _ _ Here Refl Refl Refl
        (ForcedBundleRemove 2 (retireFiber (freshFiber providerComponent Root)) _ _ Here Refl Refl Refl ForcedBundleEnd))
