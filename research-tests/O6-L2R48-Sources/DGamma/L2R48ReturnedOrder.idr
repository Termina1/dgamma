module DGamma.L2R48ReturnedOrder

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.Nat
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R33LeafBlocks
import DGamma.L2R39LeafBlock
import DGamma.L2R39ParentStem
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R45Call
import DGamma.L2R45CallFacts
import DGamma.L2R45Survivor
import DGamma.L2R45Roots
import DGamma.L2R39ReachedWindows
import DGamma.L2R47Route
import DGamma.L2R47Order
import DGamma.L2R47LeafWindows
import DGamma.L2R47ParentWindow
import DGamma.L2R47Original
import DGamma.L2R48BoundWindows
import DGamma.L2R48OrderMatrix

%default total
%unbound_implicits off


||| Root4's window and cut readbacks on the actual R44 return. Its
||| future is the checked Root5 life; no old window is compared.
export
0 actualFourthCutWindow : WindowAtNativeCuts 4 canonicalRootsTape canonicalChildTape (appendTransitions canonicalChildTape (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (DPair.snd canonicalRoot4Life)))
actualFourthCutWindow = locatePenultimateWithCuts 4 canonicalChildTape (DPair.snd canonicalRoot4Life)
  (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (DPair.snd canonicalRoot5Life))
  noEarlier noLater root4FinishInstalled (fst (finalRosterActivity 4 (There (There Here))))
  where
    0 apart0 : Not (the Nat 4 = 0)
    apart0 Refl impossible
    0 apart3 : Not (the Nat 4 = 3)
    apart3 Refl impossible
    0 apart5 : Not (the Nat 4 = 5)
    apart5 Refl impossible
    0 noEarlier : NoLifecycleBy 4 canonicalChildTape
    noEarlier = appendNoActorLife (noEarlyOnReturnedRoute 4 apart0)
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 4 (noActorInOnly apart3) canonicalNeutralLife)
    0 noLater : NoLifecycleBy 4 (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (DPair.snd canonicalRoot5Life))
    noLater = noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 4 (noActorInOnly apart5) (DPair.snd canonicalRoot5Life)


||| The terminal Root5 window starts after the actual Root4 Finish.
||| Its readbacks are stored by the constructor at its own indices.
export
0 actualFifthCutWindow : WindowAtNativeCuts 5 canonicalRootsTape (appendTransitions canonicalChildTape (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (DPair.snd canonicalRoot4Life))) canonicalRootsTape
actualFifthCutWindow = locateTerminalWithCuts 5 (appendTransitions canonicalChildTape (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (DPair.snd canonicalRoot4Life))) (DPair.snd canonicalRoot5Life)
  noEarlier (snd (finalRosterActivity 5 (There (There (There Here)))))
  (fst (finalRosterActivity 5 (There (There (There Here)))))
  where
    0 apart0 : Not (the Nat 5 = 0)
    apart0 Refl impossible
    0 apart3 : Not (the Nat 5 = 3)
    apart3 Refl impossible
    0 apart4 : Not (the Nat 5 = 4)
    apart4 Refl impossible
    0 noEarlier : NoLifecycleBy 5 (appendTransitions canonicalChildTape (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (DPair.snd canonicalRoot4Life)))
    noEarlier = appendNoActorLife (appendNoActorLife (noEarlyOnReturnedRoute 5 apart0)
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (noActorInOnly apart3) canonicalNeutralLife))
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (noActorInOnly apart4) (DPair.snd canonicalRoot4Life))
