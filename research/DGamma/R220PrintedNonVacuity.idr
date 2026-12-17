module DGamma.R220PrintedNonVacuity

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5PrintedDef60
import DGamma.Metatheory
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220OrderFreeInputs
import DGamma.R220PrintedIndependence
import DGamma.R220PrintedIterator
import DGamma.Section3Example
import Decidable.Equality

%default total
%unbound_implicits off

public export
data InitialStage : PairStage -> Type where
  InitialParent : InitialStage ParentIter
  InitialProvider : InitialStage InstallIter

||| Membership in Def. 60's family is an actual O-Insert in the tape,
||| including generated children and reserved roots that are never run.
public export
0 PairSeedFamily : {first, last : PairState} -> Transitions first last -> Nat -> PairStage -> Type
PairSeedFamily trace owner seed =
  (InitialStage seed, (parent : Parent Nat ** before : PairState ** after : PairState **
    step : Transition before after **
    (OccursIn step trace, transitionAction step = OInsert owner parent (stageComponent seed))))

0 observedSeed : PairAction -> Type
observedSeed (OInsert _ _ component) = (seed : PairStage **
  (InitialStage seed, stageComponent seed = component))
observedSeed (ORetire _) = Unit
observedSeed (ORemove _) = Unit
observedSeed (LBegin _) = Unit
observedSeed (LAdvance _) = Unit
observedSeed (LDivert _) = Unit
observedSeed (LLeave _) = Unit
observedSeed (LUnload _) = Unit

data PairSeedSpine : {first, last : PairState} -> Transitions first last -> Type where
  SeedEnd : {state : PairState} -> PairSeedSpine (NoTransitions {state})
  SeedHead : {before, middle, last : PairState} ->
    (edge : Transition before middle) -> (rest : Transitions middle last) ->
    (0 read : observedSeed (transitionAction edge)) -> PairSeedSpine rest ->
    PairSeedSpine (MoreTransitions edge rest)

0 appendSeedSpine : {first, middle, last : PairState} ->
  {left : Transitions first middle} -> {right : Transitions middle last} ->
  PairSeedSpine left -> PairSeedSpine right -> PairSeedSpine (appendTransitions left right)
appendSeedSpine SeedEnd right = right
appendSeedSpine {right} (SeedHead edge rest read tail) later =
  SeedHead edge (appendTransitions rest right) read (appendSeedSpine tail later)

0 pairPrefixSeeds : PairSeedSpine (licensedTrace r213PairPrefix)
pairPrefixSeeds = SeedHead _ _ (ParentIter ** (InitialParent, Refl))
  (SeedHead _ _ (ParentIter ** (InitialParent, Refl)) SeedEnd)

0 pairABSeedSpine : PairSeedSpine pairAB
pairABSeedSpine = appendSeedSpine pairPrefixSeeds
  (SeedHead _ _ ()
    (appendSeedSpine
      (SeedHead _ _ (InstallIter ** (InitialProvider, Refl))
        (SeedHead _ _ () (SeedHead _ _ () (SeedHead _ _ () SeedEnd))))
      (appendSeedSpine
        (SeedHead _ _ (InstallIter ** (InitialProvider, Refl))
          (SeedHead _ _ () (SeedHead _ _ () SeedEnd)))
        (SeedHead _ _ ()
          (appendSeedSpine
            (SeedHead _ _ (InstallIter ** (InitialProvider, Refl))
              (SeedHead _ _ () (SeedHead _ _ () (SeedHead _ _ () SeedEnd))))
            (SeedHead _ _ (InstallIter ** (InitialProvider, Refl))
              (SeedHead _ _ () (SeedHead _ _ () SeedEnd))))))))

0 pairBASeedSpine : PairSeedSpine pairBA
pairBASeedSpine =
  SeedHead _ _ (ParentIter ** (InitialParent, Refl))
  (SeedHead _ _ (ParentIter ** (InitialParent, Refl))
  (SeedHead _ _ ()
  (SeedHead _ _ (InstallIter ** (InitialProvider, Refl))
  (SeedHead _ _ ()
  (SeedHead _ _ ()
  (SeedHead _ _ ()
  (SeedHead _ _ (InstallIter ** (InitialProvider, Refl))
  (SeedHead _ _ ()
  (SeedHead _ _ ()
  (SeedHead _ _ ()
  (SeedHead _ _ (InstallIter ** (InitialProvider, Refl))
  (SeedHead _ _ ()
  (SeedHead _ _ ()
  (SeedHead _ _ ()
  (SeedHead _ _ (InstallIter ** (InitialProvider, Refl))
  (SeedHead _ _ ()
  (SeedHead _ _ () SeedEnd)))))))))))))))))

0 readSeed : {first, last, before, after : PairState} ->
  {trace : Transitions first last} -> (edge : Transition before after) ->
  PairSeedSpine trace -> OccursIn edge trace -> observedSeed (transitionAction edge)
readSeed edge (SeedHead edge _ read _) OccursHere = read
readSeed edge (SeedHead _ _ _ tail) (OccursLater later) = readSeed edge tail later

0 seedAtBirth : {first, last, before, after : PairState} ->
  {trace : Transitions first last} -> PairSeedSpine trace ->
  (edge : Transition before after) -> OccursIn edge trace -> (owner : Nat) ->
  (parent : Parent Nat) -> (component : PairComponent) ->
  transitionAction edge = OInsert owner parent component ->
  (seed : PairStage ** (stageComponent seed = component, PairSeedFamily trace owner seed))
seedAtBirth spine edge occurs owner parent component inserted =
  packet (replace {p = observedSeed} inserted (readSeed edge spine occurs))
  where
    0 packet : (seed : PairStage ** (InitialStage seed, stageComponent seed = component)) ->
      (seed : PairStage ** (stageComponent seed = component, PairSeedFamily trace owner seed))
    packet (seed ** (seedShape, same)) =
      (seed ** (same, (seedShape, (parent ** before ** after ** edge **
        (occurs, trans inserted (cong (OInsert owner parent) (sym same)))))))

public export
0 PairSeedCoverage : {first, last : PairState} -> Transitions first last -> Type
PairSeedCoverage trace = {before, after : PairState} ->
  (edge : Transition before after) -> OccursIn edge trace -> (owner : Nat) ->
  (parent : Parent Nat) -> (component : PairComponent) ->
  transitionAction edge = OInsert owner parent component ->
  (seed : PairStage ** (stageComponent seed = component, PairSeedFamily trace owner seed))

export
0 pairABSeedCoverage : PairSeedCoverage pairAB
pairABSeedCoverage = seedAtBirth pairABSeedSpine

export
0 pairBASeedCoverage : PairSeedCoverage pairBA
pairBASeedCoverage = seedAtBirth pairBASeedSpine

||| Both laws of the Def. 60 shape for the split callbacks of AB and BA,
||| including dormant providers. The registrar does not take O-Insert here;
||| this is not independence for the registering iteration of Def. 47.
export
0 pairABSplitCallbackIndependent : PrintedPairwise Nat PairPrintedState PairStage PairComponent
  pairPrintedSimeq exactEquality (PairSeedFamily pairAB) pairSplitStep
pairABSplitCallbackIndependent = pairSplitCallbackFamily (PairSeedFamily pairAB)

export
0 pairBASplitCallbackIndependent : PrintedPairwise Nat PairPrintedState PairStage PairComponent
  pairPrintedSimeq exactEquality (PairSeedFamily pairBA) pairSplitStep
pairBASplitCallbackIndependent = pairSplitCallbackFamily (PairSeedFamily pairBA)
