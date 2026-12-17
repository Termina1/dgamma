module DGamma.L2R108PacketCutGuards

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R93ProductionScreenFacts

%default total
%unbound_implicits off

||| Exact native guards at this physical cut, to be erased during replay.
public export
record PacketCutGuards {name, key, world, error : Type} {value : key -> Type}
    (ne : DecEq name) (ke : DecEq key) (owner, child, root : name) (moving : Component key value world error)
    {0 a, z : SystemState name key value world error} {0 core : Transitions a z} {0 ordinal : Nat}
    (cut : PhysicalCut core ordinal) (0 prior : DGamma.CP3.AvailabilityTrace name key world error value core) where
  constructor MkPacketCutGuards
  0 originalScreen : ProductionScreenFacts ne ke moving (cutSuffix cut)
  0 cutCompatible : DGamma.CP3.rootCutCompatible name key world error value ne ke moving ordinal prior = True
  0 rootNotOwner : Not (root = owner)
  0 rootNotChild : Not (root = child)
  0 earlyAbsent : lookupFiber @{ne} {name} {key} {world} {error} {value} root (registry (cutState cut)) = Nothing
  0 earlyProvision : provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value}
    (componentProvisions moving) (bindings (registry (cutState cut))) = True
  0 earlyValid : registryWellFormed @{ne} @{ke} (cutState cut) = True
