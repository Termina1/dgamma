module DGamma.CP5CanonicalTransientTree

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.Metatheory
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalTransientBirthOrder
import DGamma.CP5CanonicalTransientGeneratedControls
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

private
TransientAction : Type
TransientAction = Action Nat Bool (const Unit) Unit Unit

private
data TreePlan : (ordinalL : Nat) -> (indexL : RegistrationIndexState Nat) ->
  (ordinalR : Nat) -> (indexR : RegistrationIndexState Nat) -> List TransientAction -> List TransientAction -> RegistrationIndexState Nat -> RegistrationIndexState Nat -> Type where
  TreeDone : {l, r : Nat} -> {il, ir : RegistrationIndexState Nat} -> TreePlan l il r ir [] [] il ir
  TreeOtherL : {l, r : Nat} -> {il, ir : RegistrationIndexState Nat} -> {a : TransientAction} ->
    {xs, ys : List TransientAction} -> {fl, fr : RegistrationIndexState Nat} -> (0 notBirth : isGeneratedRegistrationAction a = False) ->
    TreePlan (S l) (advanceRegistrationIndex @{transientNames} l a il) r ir xs ys fl fr -> TreePlan l il r ir (a :: xs) ys fl fr
  TreeOtherR : {l, r : Nat} -> {il, ir : RegistrationIndexState Nat} -> {a : TransientAction} ->
    {xs, ys : List TransientAction} -> {fl, fr : RegistrationIndexState Nat} -> (0 notBirth : isGeneratedRegistrationAction a = False) ->
    TreePlan l il (S r) (advanceRegistrationIndex @{transientNames} r a ir) xs ys fl fr -> TreePlan l il r ir xs (a :: ys) fl fr
  TreeMatched : {l, r, child : Nat} -> {component : Component Bool (const Unit) Unit Unit} -> {il, ir : RegistrationIndexState Nat} -> {xs, ys : List TransientAction} -> {fl, fr : RegistrationIndexState Nat} ->
    (0 openL : nonUnloadWord xs = True) -> (0 openR : nonUnloadWord ys = True) ->
    RegistrationEventMatch transientBirthBijection
      (registrationEventAt @{transientNames} l il child 0 component)
      (registrationEventAt @{transientNames} r ir child 0 component) ->
    TreePlan (S l) (advanceSurvivingRegistrationIndex @{transientNames} l child 0 component il)
      (S r) (advanceSurvivingRegistrationIndex @{transientNames} r child 0 component ir) xs ys fl fr ->
    TreePlan l il r ir (OInsert child (ChildOf 0) component :: xs) (OInsert child (ChildOf 0) component :: ys) fl fr

private
0 staysOpen : (index : RegistrationIndexState Nat) -> (ordinal, child : Nat) -> (component : Component Bool (const Unit) Unit Unit) ->
  {first, end : TransientState} -> {xs : List TransientAction} -> {tape : Transitions first end} ->
  CanonicalWord transientNames transientKeys xs tape -> nonUnloadWord xs = True ->
  NoParentUnload (eventParent (registrationEventAt @{transientNames} ordinal index child 0 component)) tape
staysOpen (MkRegistrationIndexState _ _ _ _) ordinal child component tape safe = wordNoUnload 0 tape safe

private
0 traceTreePlan : {l, r : Nat} -> {il, ir, fl, fr : RegistrationIndexState Nat} -> {xs, ys : List TransientAction} ->
  {firstL, firstR, endL, endR : TransientState} -> {left : Transitions firstL endL} -> {right : Transitions firstR endR} ->
  (plan : TreePlan l il r ir xs ys fl fr) -> CanonicalWord transientNames transientKeys xs left ->
  CanonicalWord transientNames transientKeys ys right ->
  RegistrationTraceCorrespondence transientNames transientBirthBijection l il left fl
    r ir right fr [] []
traceTreePlan TreeDone WordEnd WordEnd = RegistrationCorrespondenceEnd
traceTreePlan (TreeOtherL nonBirth tail) (WordStep action tag checked rest other) right =
  SkipLeftNonRegistration action (Fired transientNames transientKeys action tag checked) rest Refl nonBirth (traceTreePlan tail other right)
traceTreePlan (TreeOtherR nonBirth tail) left (WordStep action tag checked rest other) =
  SkipRightNonRegistration action (Fired transientNames transientKeys action tag checked) rest Refl nonBirth (traceTreePlan tail left other)
traceTreePlan {l} {r} {il} {ir} (TreeMatched {child} {component} openL openR matched tail) left right =
  case left of
    WordStep _ tagL ranL restL otherL => case right of
      WordStep _ tagR ranR restR otherR =>
        QueueLeftGeneratedRegistration (Fired transientNames transientKeys (OInsert child (ChildOf 0) component) tagL ranL) restL Refl
          (MkSurvivingRegistration (leftMatchedActivation matched) (leftActivationPresent matched) (staysOpen il l child component otherL openL))
          (MatchRightWithPendingLeft (Fired transientNames transientKeys (OInsert child (ChildOf 0) component) tagR ranR) restR Refl
            (MkSurvivingRegistration (rightMatchedActivation matched) (rightActivationPresent matched) (staysOpen ir r child component otherR openR))
            [] (registrationEventAt @{transientNames} l il child 0 component) [] matched (traceTreePlan tail otherL otherR))

private
0 rootActivationMatch : {left, right : RegistrationEvent Nat Bool Unit Unit (const Unit)} ->
  eventComponent left = eventComponent right ->
  eventParentActivation left = Just (MkRegistrationActivation (MkRegistrationGeneration 0 0) 1) ->
  eventParentActivation right = Just (MkRegistrationActivation (MkRegistrationGeneration 0 0) 4) ->
  swapTransientStamp (eventChildGeneration left) = eventChildGeneration right ->
  eventChildPosition left = eventChildPosition right -> RegistrationEventMatch transientBirthBijection left right
rootActivationMatch component leftOpen rightOpen names position =
  MkRegistrationEventMatch component (MkRegistrationActivation (MkRegistrationGeneration 0 0) 1)
    (MkRegistrationActivation (MkRegistrationGeneration 0 0) 4) leftOpen rightOpen names Refl position

private
0 completeTreePlan : (fl : RegistrationIndexState Nat ** fr : RegistrationIndexState Nat **
  TreePlan 0 emptyRegistrationIndex 0 emptyRegistrationIndex (traceWord False) (traceWord True) fl fr)
completeTreePlan = (_ ** _ **
  TreeOtherL Refl (TreeOtherL Refl
  (TreeOtherR Refl (TreeOtherR Refl (TreeOtherR Refl (TreeOtherR Refl (TreeOtherR Refl
  (TreeMatched Refl Refl (rootActivationMatch Refl Refl Refl Refl Refl)
  (TreeOtherL Refl (TreeOtherL Refl (TreeOtherL Refl (TreeOtherL Refl (TreeOtherL Refl (TreeOtherL Refl
  (TreeOtherR Refl (TreeOtherR Refl (TreeOtherR Refl
  (TreeMatched Refl Refl (rootActivationMatch Refl Refl Refl Refl Refl)
  (TreeOtherL Refl (TreeOtherL Refl (TreeOtherL Refl
  (TreeOtherR Refl (TreeOtherR Refl (TreeOtherR Refl TreeDone))))))))))))))))))))))))

private
0 rootOnlyLive : GenerationEnvironment Nat
rootOnlyLive = [(0, MkRegistrationGeneration 0 0)]

private
0 leftPlanCensus : indexedLiveGenerations (DPair.fst completeTreePlan) = rootOnlyLive
leftPlanCensus = Refl

private
0 rightPlanCensus : indexedLiveGenerations (DPair.fst (DPair.snd completeTreePlan)) = rootOnlyLive
rightPlanCensus = Refl

private
0 currentOnlyRoot : (actor : Nat) -> (stamp : RegistrationGeneration Nat) ->
  lookupCurrentGeneration @{transientNames} actor rootOnlyLive = Just stamp ->
  (swapTransientStamp stamp = stamp, lookupCurrentGeneration @{transientNames} actor rootOnlyLive = Just stamp)
currentOnlyRoot Z _ Refl = (Refl, Refl)
currentOnlyRoot (S actor) stamp absent = void (nothingIsNotJust absent)

private
0 buildTransientTrees : {firstL, firstR, endL, endR : TransientState} ->
  {left : Transitions firstL endL} -> {right : Transitions firstR endR} ->
  CanonicalWord transientNames transientKeys (traceWord False) left ->
  CanonicalWord transientNames transientKeys (traceWord True) right ->
  (tree : RegistrationCorrespondenceByGeneration transientNames transientBirthBijection left right **
    CurrentEndpointRenaming transientNames transientKeys transientBirthBijection left right tree)
buildTransientTrees {left} {right} labelsL labelsR =
  let 0 tree : RegistrationCorrespondenceByGeneration transientNames transientBirthBijection left right
      tree = MkRegistrationCorrespondenceByGeneration (DPair.fst completeTreePlan) (DPair.fst (DPair.snd completeTreePlan))
        (traceTreePlan (DPair.snd (DPair.snd completeTreePlan)) labelsL labelsR)
  in (tree ** endpoint tree leftPlanCensus rightPlanCensus)
  where
    0 endpoint : (tree : RegistrationCorrespondenceByGeneration transientNames transientBirthBijection left right) ->
      leftFinalGenerations tree = rootOnlyLive -> rightFinalGenerations tree = rootOnlyLive ->
      CurrentEndpointRenaming transientNames transientKeys transientBirthBijection left right tree
    endpoint tree censusL censusR = MkCurrentEndpointRenaming identityNameBijection (\_, _, _, _ => Refl) (\_, _, _, _ => Refl)
      (\actor, stamp, found => Right (stamp ** rewrite censusR in currentOnlyRoot actor stamp
        (trans (cong (lookupCurrentGeneration @{transientNames} actor) (sym censusL)) found)))
      (\actor, stamp, found => Right (stamp ** rewrite censusL in currentOnlyRoot actor stamp
        (trans (cong (lookupCurrentGeneration @{transientNames} actor) (sym censusR)) found)))

export
0 transientTrees :
  (tree : RegistrationCorrespondenceByGeneration transientNames transientBirthBijection
    (certifiedTrace (transientTape False)) (certifiedTrace (transientTape True)) **
    CurrentEndpointRenaming transientNames transientKeys transientBirthBijection
      (certifiedTrace (transientTape False)) (certifiedTrace (transientTape True)) tree)
transientTrees = buildTransientTrees {firstL = transientStart} {firstR = transientStart}
  {endL = certifiedFinal (transientTape False)} {endR = certifiedFinal (transientTape True)}
  {left = certifiedTrace (transientTape False)} {right = certifiedTrace (transientTape True)}
  (transientWordEvidence False) (transientWordEvidence True)
