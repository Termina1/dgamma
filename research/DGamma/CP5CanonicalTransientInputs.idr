module DGamma.CP5CanonicalTransientInputs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5CanonicalTransientBirthOrder
import DGamma.CP5CanonicalTransientGeneratedControls
import DGamma.CP5CanonicalTransientTree
import Decidable.Equality

%default total
%unbound_implicits off

private
TransientAction : Type
TransientAction = Action Nat Bool (const Unit) Unit Unit

private
data RootBirthPlan : Nat -> List TransientAction -> Nat -> List TransientAction -> Type where
  RootBirthDone : {l, r : Nat} -> RootBirthPlan l [] r []
  RootBirthSkipL : {l, r : Nat} -> {act : TransientAction} -> {xs, ys : List TransientAction} ->
    (0 other : isExternalRootBirthAction act = False) -> RootBirthPlan (S l) xs r ys -> RootBirthPlan l (act :: xs) r ys
  RootBirthSkipR : {l, r : Nat} -> {act : TransientAction} -> {xs, ys : List TransientAction} ->
    (0 other : isExternalRootBirthAction act = False) -> RootBirthPlan l xs (S r) ys -> RootBirthPlan l xs r (act :: ys)
  RootBirthPair : {l, r, actor : Nat} -> {component : Component Bool (const Unit) Unit Unit} ->
    {xs, ys : List TransientAction} ->
    (0 stamp : swapTransientStamp (MkRegistrationGeneration actor l) = MkRegistrationGeneration actor r) ->
    RootBirthPlan (S l) xs (S r) ys -> RootBirthPlan l (OInsert actor Root component :: xs) r (OInsert actor Root component :: ys)

private
0 carryRootBirthPlan : {l, r : Nat} -> {xs, ys : List TransientAction} -> {firstL, firstR, endL, endR : TransientState} ->
  {left : Transitions firstL endL} -> {right : Transitions firstR endR} ->
  RootBirthPlan l xs r ys -> CanonicalWord transientNames transientKeys xs left -> CanonicalWord transientNames transientKeys ys right ->
  ExternalRootBirthCorrespondence transientBirthBijection l left r right
carryRootBirthPlan RootBirthDone WordEnd WordEnd = ExternalRootBirthCorrespondenceEnd
carryRootBirthPlan (RootBirthSkipL nonRoot later) (WordStep action tag checked rest labels) right =
  SkipLeftNonExternalRootBirth action (Fired transientNames transientKeys action tag checked) rest Refl nonRoot
    (carryRootBirthPlan later labels right)
carryRootBirthPlan (RootBirthSkipR nonRoot later) left (WordStep action tag checked rest labels) =
  SkipRightNonExternalRootBirth action (Fired transientNames transientKeys action tag checked) rest Refl nonRoot
    (carryRootBirthPlan later left labels)
carryRootBirthPlan (RootBirthPair {actor} {component} stamp later) left right = case left of
  WordStep _ tagL runL restL labelsL => case right of
    WordStep _ tagR runR restR labelsR =>
      MatchExternalRootBirth (Fired transientNames transientKeys (OInsert actor Root component) tagL runL) restL
        (Fired transientNames transientKeys (OInsert actor Root component) tagR runR) restR Refl Refl stamp
        (carryRootBirthPlan later labelsL labelsR)

private
0 transientRootBirthPlan : RootBirthPlan 0 (traceWord False) 0 (traceWord True)
transientRootBirthPlan =
  RootBirthPair Refl ( RootBirthSkipL Refl ( RootBirthSkipL Refl ( RootBirthSkipL Refl ( RootBirthSkipL Refl ( RootBirthSkipL Refl ( RootBirthPair Refl ( RootBirthSkipL Refl ( RootBirthSkipL Refl ( RootBirthSkipL Refl ( RootBirthSkipL Refl ( RootBirthSkipL Refl ( RootBirthSkipL Refl ( RootBirthSkipR Refl ( RootBirthSkipR Refl ( RootBirthSkipR Refl ( RootBirthSkipR Refl ( RootBirthSkipR Refl ( RootBirthSkipR Refl ( RootBirthSkipR Refl ( RootBirthSkipR Refl ( RootBirthSkipR Refl ( RootBirthSkipR Refl ( RootBirthSkipR Refl (RootBirthDone))))))))))))))))))))))))

private
0 matchTransientRootBirths :
  ExternalRootBirthCorrespondence transientBirthBijection 0 (certifiedTrace (transientTape False)) 0 (certifiedTrace (transientTape True))
matchTransientRootBirths = carryRootBirthPlan {l = 0} {r = 0} {xs = traceWord False} {ys = traceWord True}
  {firstL = transientStart} {firstR = transientStart} {endL = certifiedFinal (transientTape False)}
  {endR = certifiedFinal (transientTape True)} {left = certifiedTrace (transientTape False)} {right = certifiedTrace (transientTape True)}
  transientRootBirthPlan (transientWordEvidence False) (transientWordEvidence True)

export
0 transientInputAgreement :
  (inputs : SameOrchestrationModuloGenerated transientNames transientKeys
    (certifiedTrace (transientTape False)) (certifiedTrace (transientTape True)) **
    GeneratedOrchestrationMatched Nat Bool Unit Unit (const Unit) transientNames
      (certifiedTrace (transientTape False)) (certifiedTrace (transientTape True)) (generatedGenerationBijection inputs))
transientInputAgreement = case transientTrees of
  (tree ** endpoint) => (MkSameOrchestrationModuloGenerated transientBirthBijection
    (sameRootsFromProjection transientNames (certifiedTrace (transientTape False)) (certifiedTrace (transientTape True))
      transientRootProjectionsAgree) matchTransientRootBirths tree endpoint ** transientGeneratedControls)

export
0 transientSameInputs : SameOrchestrationModuloGenerated transientNames transientKeys
  (certifiedTrace (transientTape False)) (certifiedTrace (transientTape True))
transientSameInputs = DPair.fst transientInputAgreement
