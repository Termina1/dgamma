module DGamma.R248InspectedRangesNotLegacy

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213ProvisionSource
import DGamma.R213TwoProvisionPlan
import DGamma.R247FindSharedProvision
import DGamma.R247FindNativeChildRelease
import DGamma.R247InspectRootControls
import DGamma.R247InspectOneRootBundle
import DGamma.R247InspectOwnerCore
import DGamma.R247InspectOutsideLifecycle
import DGamma.R247InspectInstalled
import DGamma.R247InspectLocatedBlock
import DGamma.R247InspectInlineAttachedOwner
import DGamma.R247R213InspectLeft
import DGamma.R248R213InspectRight
import DGamma.R220BATrajectory
import DGamma.R221BABlockShape
import DGamma.R248InspectNativeRange
import DGamma.R224LegacySyntax
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| All four reconstructed attached ranges succeed as expanded blocks but
||| fail the legacy syntax recognition. The inspected owner blocks are not
||| silently fed to the one-step legacy selector. This is classification,
||| not impossibility of an expanded whole-block operation.
public export
0 r248InspectedRangesNotLegacy :
  [map (\block => legacyBodySyntax (blockActorOnly block)) r247R213InspectLeft,
   map (\block => legacyBodySyntax (blockActorOnly block)) r248R213InspectRight,
   map (\block => legacyBodySyntax (blockActorOnly block))
     (r248InspectNativeRange (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 2 4 2
       (licensedTrace (snd r220BAPlan)) (licensedAlignment (snd r220BAPlan))),
   map (\block => legacyBodySyntax (blockActorOnly block))
     (r248InspectNativeRange (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 4 10 4 2
       (licensedTrace (snd r220BAPlan)) (licensedAlignment (snd r220BAPlan)))] =
  [Just False, Just False, Just False, Just False]
r248InspectedRangesNotLegacy = Refl
