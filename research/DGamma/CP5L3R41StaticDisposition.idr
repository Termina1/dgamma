module DGamma.CP5L3R41StaticDisposition

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Static projection of the two literal original registry queries. The
||| ordinary branch carries only component, parent and retirement; CP3's
||| full inert packets justify the three exception branches.
public export
record L3R41StaticDisposition
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key}
  {0 firstL, endL, firstR, endR : SystemState name key value world error}
  {0 tapeL : Transitions firstL endL} {0 tapeR : Transitions firstR endR}
  (0 inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) (0 actorL, actorR : name) where
  constructor MkL3R41StaticDisposition
  0 staticDisposition :
    Either (cellL : Fiber name key value world error ** cellR : Fiber name key value world error **
      ( lookupFiber {name} {key} {value} {world} {error} @{nameEq} actorL (registry endL) = Just cellL,
        lookupFiber {name} {key} {value} {world} {error} @{nameEq} actorR (registry endR) = Just cellR,
        fiberComponent cellL = fiberComponent cellR,
        ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) (fiberParent cellL) (fiberParent cellR),
        retired cellL = retired cellR ))
      (Either
        (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actorL (registry endL) = Nothing,
         lookupFiber {name} {key} {value} {world} {error} @{nameEq} actorR (registry endR) = Nothing)
        (Either
          (VestigialEndpointGeneration name key world error value nameEq keyEq (leftFinalGenerations (generatedRegistrationTree inputs))
             (leftDeletedGenerations (generatedRegistrationTree inputs)) actorL endL,
           lookupFiber {name} {key} {value} {world} {error} @{nameEq} actorR (registry endR) = Nothing)
          (Either
            (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actorL (registry endL) = Nothing,
             VestigialEndpointGeneration name key world error value nameEq keyEq (rightFinalGenerations (generatedRegistrationTree inputs))
               (rightDeletedGenerations (generatedRegistrationTree inputs)) actorR endR)
            (VestigialEndpointGeneration name key world error value nameEq keyEq (leftFinalGenerations (generatedRegistrationTree inputs))
               (leftDeletedGenerations (generatedRegistrationTree inputs)) actorL endL,
             VestigialEndpointGeneration name key world error value nameEq keyEq (rightFinalGenerations (generatedRegistrationTree inputs))
               (rightDeletedGenerations (generatedRegistrationTree inputs)) actorR endR))))
