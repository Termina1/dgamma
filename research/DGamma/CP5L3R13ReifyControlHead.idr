module DGamma.CP5L3R13ReifyControlHead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R13ControlHead
import DGamma.CP5L3R13ControlHeadWitness
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 l3r13ReifyControlHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (site : Nat) -> (live : GenerationEnvironment name) ->
  (source : SystemState name key value world error) -> (action : Action name key value world error) ->
  {row : (Nat, Bool, RegistrationGeneration name)} ->
  Elem row (l3r13ControlHead nameEq site live source action) ->
  L3R13ControlHeadWitness nameEq site live source action row
l3r13ReifyControlHead {name} {key} {world} {error} {value} nameEq site live source action {row} member =
  case action of
    OInsert _ _ _ => impossibleEmpty member
    ORetire owner => atFiber False owner (lookupFiber {name} {key} {world} {error} {value} @{nameEq} owner (registry source)) Refl member
    ORemove owner => atFiber True owner (lookupFiber {name} {key} {world} {error} {value} @{nameEq} owner (registry source)) Refl member
    LBegin _ => impossibleEmpty member
    LAdvance _ => impossibleEmpty member
    LDivert _ => impossibleEmpty member
    LLeave _ => impossibleEmpty member
    LUnload _ => impossibleEmpty member
  where
    0 impossibleEmpty : {result, entry : Type} -> {picked : entry} -> Elem picked [] -> result
    impossibleEmpty Here impossible
    impossibleEmpty (There _) impossible

    0 headFor : Bool -> name -> List (Nat, Bool, RegistrationGeneration name)
    headFor kind owner = l3r13ControlHead nameEq site live source
      (generatedOrchestrationAction name key world error value kind owner)

    0 fiberAbsent : (kind : Bool) -> (owner : name) ->
      (0 found : lookupFiber {name} {key} {world} {error} {value} @{nameEq} owner (registry source) = Nothing) ->
      headFor kind owner = []
    fiberAbsent False owner found = rewrite found in Refl
    fiberAbsent True owner found = rewrite found in Refl

    0 rootSkipped : (kind : Bool) -> (owner : name) -> (fiber : Fiber name key value world error) ->
      (0 found : lookupFiber {name} {key} {world} {error} {value} @{nameEq} owner (registry source) = Just fiber) ->
      (0 root : fiberParent fiber = Root) -> headFor kind owner = []
    rootSkipped False owner fiber found root = rewrite found in rewrite root in Refl
    rootSkipped True owner fiber found root = rewrite found in rewrite root in Refl

    0 missingStamp : (kind : Bool) -> (owner : name) -> (fiber : Fiber name key value world error) -> (parent : name) ->
      (0 found : lookupFiber {name} {key} {world} {error} {value} @{nameEq} owner (registry source) = Just fiber) ->
      (0 child : fiberParent fiber = ChildOf parent) ->
      (0 current : lookupCurrentGeneration @{nameEq} owner live = Nothing) -> headFor kind owner = []
    missingStamp False owner fiber parent found child current = rewrite found in rewrite child in rewrite current in Refl
    missingStamp True owner fiber parent found child current = rewrite found in rewrite child in rewrite current in Refl

    0 exactStamp : (kind : Bool) -> (owner : name) -> (fiber : Fiber name key value world error) ->
      (parent : name) -> (stamp : RegistrationGeneration name) ->
      (0 found : lookupFiber {name} {key} {world} {error} {value} @{nameEq} owner (registry source) = Just fiber) ->
      (0 child : fiberParent fiber = ChildOf parent) ->
      (0 current : lookupCurrentGeneration @{nameEq} owner live = Just stamp) -> headFor kind owner = [(site, kind, stamp)]
    exactStamp False owner fiber parent stamp found child current = rewrite found in rewrite child in rewrite current in Refl
    exactStamp True owner fiber parent stamp found child current = rewrite found in rewrite child in rewrite current in Refl

    0 atCurrent : (kind : Bool) -> (owner : name) -> (fiber : Fiber name key value world error) ->
      (parent : name) ->
      (0 found : lookupFiber {name} {key} {world} {error} {value} @{nameEq} owner (registry source) = Just fiber) ->
      (0 child : fiberParent fiber = ChildOf parent) ->
      (observed : Maybe (RegistrationGeneration name)) ->
      (0 current : lookupCurrentGeneration @{nameEq} owner live = observed) -> Elem row (headFor kind owner) ->
      L3R13ControlHeadWitness nameEq site live source (generatedOrchestrationAction name key world error value kind owner) row
    atCurrent kind owner fiber parent found child Nothing current at =
      impossibleEmpty (replace {p = Elem row} (missingStamp kind owner fiber parent found child current) at)
    atCurrent kind owner fiber parent found child (Just stamp) current at =
      finish (replace {p = Elem row} (exactStamp kind owner fiber parent stamp found child current) at)
      where
        0 finish : {picked : (Nat, Bool, RegistrationGeneration name)} -> Elem picked [(site, kind, stamp)] ->
          L3R13ControlHeadWitness nameEq site live source (generatedOrchestrationAction name key world error value kind owner) picked
        finish Here = L3R13ControlObserved owner kind fiber parent stamp found child current
        finish (There later) = impossibleEmpty later

    0 atParent : (kind : Bool) -> (owner : name) -> (fiber : Fiber name key value world error) ->
      (0 found : lookupFiber {name} {key} {world} {error} {value} @{nameEq} owner (registry source) = Just fiber) ->
      (observed : Parent name) -> (0 child : fiberParent fiber = observed) -> Elem row (headFor kind owner) ->
      L3R13ControlHeadWitness nameEq site live source (generatedOrchestrationAction name key world error value kind owner) row
    atParent kind owner fiber found Root child at =
      impossibleEmpty (replace {p = Elem row} (rootSkipped kind owner fiber found child) at)
    atParent kind owner fiber found (ChildOf parent) child at =
      atCurrent kind owner fiber parent found child (lookupCurrentGeneration @{nameEq} owner live) Refl at

    0 atFiber : (kind : Bool) -> (owner : name) -> (observed : Maybe (Fiber name key value world error)) ->
      (0 found : lookupFiber {name} {key} {world} {error} {value} @{nameEq} owner (registry source) = observed) ->
      Elem row (headFor kind owner) ->
      L3R13ControlHeadWitness nameEq site live source (generatedOrchestrationAction name key world error value kind owner) row
    atFiber kind owner Nothing found at = impossibleEmpty (replace {p = Elem row} (fiberAbsent kind owner found) at)
    atFiber kind owner (Just fiber) found at = atParent kind owner fiber found (fiberParent fiber) Refl at
