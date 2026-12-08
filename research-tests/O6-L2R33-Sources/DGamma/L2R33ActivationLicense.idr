module DGamma.L2R33ActivationLicense

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP3StatementChecks
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.L2R10OrdinalData
import DGamma.L2R23ChainWord
import DGamma.L2R33RegistrationPrefix
import DGamma.L2R33ActivationReplay
import Data.List
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Once a child really retires before a recovery edge, later native suffix
||| steps cannot change that historic retirement witness.
0 appendRetiresBefore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {parent, child : name} -> {0 first, middle, end : SystemState name key value world error} ->
  {0 front : Transitions first middle} -> (tail : Transitions middle end) ->
  ChildRetiresBeforeRecovery parent child front -> ChildRetiresBeforeRecovery parent child (appendTransitions front tail)
appendRetiresBefore tail (ChildRetiresNow step rest event) = ChildRetiresNow step (appendTransitions rest tail) event
appendRetiresBefore tail (ChildRetiresLater step rest safe earlier) =
  ChildRetiresLater step (appendTransitions rest tail) safe (appendRetiresBefore tail earlier)

0 appendNoRecovery : {name, key, world, error : Type} -> {value : key -> Type} ->
  {parent : name} -> {0 first, middle, end : SystemState name key value world error} ->
  {0 front : Transitions first middle} -> {tail : Transitions middle end} ->
  NoParentRecovery parent front -> NoParentRecovery parent tail -> NoParentRecovery parent (appendTransitions front tail)
appendNoRecovery NoParentRecoveryEnd after = after
appendNoRecovery {tail} (NoParentRecoveryStep step rest safe earlier) after =
  NoParentRecoveryStep step (appendTransitions rest tail) safe (appendNoRecovery earlier after)
