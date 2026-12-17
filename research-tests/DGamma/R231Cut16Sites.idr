module DGamma.R231Cut16Sites

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5RawClosingRankSpike
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R221PhysicalOccurrence
import DGamma.R231OccupiedBegin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Real source birth at ordinal 15 on the actual entire licensed R213 run.
public export
0 cut16SourceRoot : (hit : LocatedActionOccurrence (OInsert 2 Root providerComponent) (licensedTrace r213PairPlan) **
  locatedActionOrdinal hit = 15)
cut16SourceRoot = r221LocateRead (licensedTrace r213PairPlan) 15 (OInsert 2 Root providerComponent) Refl

public export
0 cut16SourceBegin : (hit : LocatedActionOccurrence (LBegin 4) (licensedTrace r213PairPlan) **
  locatedActionOrdinal hit = 2)
cut16SourceBegin = r221LocateRead (licensedTrace r213PairPlan) 2 (LBegin 4) Refl

public export
0 cut16SourceChild : (hit : LocatedActionOccurrence (OInsert 5 (ChildOf 4) providerComponent) (licensedTrace r213PairPlan) **
  locatedActionOrdinal hit = 3)
cut16SourceChild = r221LocateRead (licensedTrace r213PairPlan) 3 (OInsert 5 (ChildOf 4) providerComponent) Refl

||| The two original payloads share the same actual ServiceA declaration.
public export
0 cut16ProviderOverlap : provisionOverlap @{the (DecEq ToyKey) %search}
  (componentProvisions providerComponent) (componentProvisions providerComponent) = True
cut16ProviderOverlap = sharedDeclarationOverlap (the (DecEq ToyKey) %search) ServiceA
  (componentProvisions providerComponent) (componentProvisions providerComponent) Here Here
