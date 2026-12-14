module DGamma.R248ForcedRootSlots

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213ProvisionSource
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R240SealedHead
import DGamma.R247ControlPhase
import DGamma.R248ToyRootAt
import DGamma.R248ToyControlRead
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Distinct native eligibility checks at both forced birth positions on
||| each tape. Root labels are literal external inputs at these positions;
||| the R220 operational origin permutation is a separate correspondence.
public export
0 r248ForcedRootSlots :
  ((hit : LocatedActionOccurrence (OInsert 6 Root providerComponent) (licensedTrace r213PairPlan) **
     (locatedActionOrdinal hit = 7, r240TagAt 7 (licensedTrace r213PairPlan) = Just OInsertTag,
      lookupFiber @{the (DecEq Nat) %search} {name = Nat} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String} 6 (registry (actionBeforeState hit)) = Nothing,
      provisionsDisjointFrom @{the (DecEq ToyKey) %search} {name = Nat} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String}
        (componentProvisions providerComponent) (bindings (registry (actionBeforeState hit))) = True)),
   (hit : LocatedActionOccurrence (OInsert 2 Root providerComponent) (licensedTrace r213PairPlan) **
     (locatedActionOrdinal hit = 15, r240TagAt 15 (licensedTrace r213PairPlan) = Just OInsertTag,
      lookupFiber @{the (DecEq Nat) %search} {name = Nat} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String} 2 (registry (actionBeforeState hit)) = Nothing,
      provisionsDisjointFrom @{the (DecEq ToyKey) %search} {name = Nat} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String}
        (componentProvisions providerComponent) (bindings (registry (actionBeforeState hit))) = True)),
   (hit : LocatedActionOccurrence (OInsert 6 Root providerComponent) (licensedTrace (snd r220BAPlan)) **
     (locatedActionOrdinal hit = 7, r240TagAt 7 (licensedTrace (snd r220BAPlan)) = Just OInsertTag,
      lookupFiber @{the (DecEq Nat) %search} {name = Nat} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String} 6 (registry (actionBeforeState hit)) = Nothing,
      provisionsDisjointFrom @{the (DecEq ToyKey) %search} {name = Nat} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String}
        (componentProvisions providerComponent) (bindings (registry (actionBeforeState hit))) = True)),
   (hit : LocatedActionOccurrence (OInsert 2 Root providerComponent) (licensedTrace (snd r220BAPlan)) **
     (locatedActionOrdinal hit = 15, r240TagAt 15 (licensedTrace (snd r220BAPlan)) = Just OInsertTag,
      lookupFiber @{the (DecEq Nat) %search} {name = Nat} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String} 2 (registry (actionBeforeState hit)) = Nothing,
      provisionsDisjointFrom @{the (DecEq ToyKey) %search} {name = Nat} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String}
        (componentProvisions providerComponent) (bindings (registry (actionBeforeState hit))) = True)))
r248ForcedRootSlots =
  (r248ToyRootAt (licensedTrace r213PairPlan) (licensedAlignment r213PairPlan)
     (FS (FS (FS (FS (FS (FS (FS FZ))))))) 6 providerComponent Refl,
   r248ToyRootAt (licensedTrace r213PairPlan) (licensedAlignment r213PairPlan)
     (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))) 2 providerComponent Refl,
   r248ToyRootAt (licensedTrace (snd r220BAPlan)) (licensedAlignment (snd r220BAPlan))
     (FS (FS (FS (FS (FS (FS (FS FZ))))))) 6 providerComponent Refl,
   r248ToyRootAt (licensedTrace (snd r220BAPlan)) (licensedAlignment (snd r220BAPlan))
     (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))) 2 providerComponent Refl)
