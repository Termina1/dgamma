module DGamma.CP5ReachedPrintedPremises

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP5PrintedDef60
import DGamma.CP5PrintedSimeq
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Def. 60's family really consists of the initial iterators of all and
||| only the physical births on the given trace, including dormant fibers.
public export
record PrintedBirthFamily
  {name, key, world, error, stage : Type} {value : key -> Type}
  {initial, final : SystemState name key value world error}
  (trace : Transitions initial final)
  (componentOf : stage -> Component key value world error)
  (installed : name -> stage -> Type) where
  constructor MkPrintedBirthFamily
  0 printedBirthAuthentic : (actor : name) -> (seed : stage) -> installed actor seed ->
    (parent : Parent name ** before : SystemState name key value world error **
     after : SystemState name key value world error ** edge : Transition before after **
     (OccursIn edge trace, transitionAction edge = OInsert actor parent (componentOf seed)))
  0 printedBirthComplete : {before, after : SystemState name key value world error} ->
    (edge : Transition before after) -> OccursIn edge trace -> (actor : name) -> (parent : Parent name) ->
    (component : Component key value world error) -> transitionAction edge = OInsert actor parent component ->
    (seed : stage ** (componentOf seed = component, installed actor seed))

||| The printed assertion itself is full Eq. (54)/(55), with Eq. (53)
||| as its state equivalence. Endpoint proofs below do not interpret it as
||| either native all-origin replay or exact native local recovery.
public export
record PrintedTapeIndependent
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key) (values : (k : key) -> Equivalence (value k))
  {initial, final : SystemState name key value world error} (trace : Transitions initial final) where
  constructor MkPrintedTapeIndependent
  0 printedStage : Type
  0 seedComponent : printedStage -> Component key value world error
  0 seedInstalled : name -> printedStage -> Type
  0 stageEquivalence : Equivalence printedStage
  0 interpretPrintedStage : name -> printedStage -> PrintedState name key value world error ->
    Maybe (PrintedYield (PrintedState name key value world error) printedStage (Component key value world error))
  0 printedBirths : PrintedBirthFamily trace seedComponent seedInstalled
  0 printedDef60 : PrintedPairwise name (PrintedState name key value world error) printedStage (Component key value world error)
    (printedStateEquivalence nameEq keyEq values) stageEquivalence seedInstalled interpretPrintedStage
