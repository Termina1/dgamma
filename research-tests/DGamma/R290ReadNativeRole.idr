module DGamma.R290ReadNativeRole

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R279BodyOrchestrationAt
import DGamma.R279CoreOrchestrationCell
import DGamma.R279BundleOrchestrationCell
import DGamma.R287RoleControlAt
import DGamma.R290NativeRoleAt

%default total
%unbound_implicits off

||| Native classification on the actual R279 origin, before imposing
||| contact. Only the two original control constructors give an R287
||| witness; neither kind of birth is treated as a control with a row.
public export
0 r290ReadNativeRole :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, sourceLast, a, b : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source} ->
  {edge : Transition a b} -> (role : R279BodyOrchestrationAt block edge) -> R290NativeRoleAt (orchestrationOrigin role)
r290ReadNativeRole {name} {key} {world} {error} {value} {nameEq} {keyEq} {owner} {edge} role =
  read (orchestrationOrigin role) Refl
  where
    0 read :
      (seen : Either (OccursIn edge (originalCore role), R279CoreOrchestrationCell nameEq keyEq owner edge)
        (OccursIn edge (originalBundle role), R279BundleOrchestrationCell nameEq keyEq owner (originalCore role) edge)) ->
      (0 exact : orchestrationOrigin role = seen) -> R290NativeRoleAt (orchestrationOrigin role)
    read (Left (member, R279CoreChildBirth child component row)) exact =
      replace {p = R290NativeRoleAt} (sym exact) (R290CoreBirthAt member child component row)
    read (Right (member, R279BundleRootBirth prior root component row reason)) exact =
      replace {p = R290NativeRoleAt} (sym exact) (R290AttachedBirthAt member prior root component row reason)
    read (Left (member, R279CoreChildControl child control row)) exact =
      replace {p = R290NativeRoleAt} (sym exact)
        (R290ControlAt child (ChildOf owner) control row (R287CoreControlAt control member row))
    read (Right (member, R279BundleRootControl prior root control earlier row)) exact =
      replace {p = R290NativeRoleAt} (sym exact)
        (R290ControlAt root Root control row (R287AttachedControlAt control member prior earlier row))
