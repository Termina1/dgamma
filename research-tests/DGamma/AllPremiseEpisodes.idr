module DGamma.AllPremiseEpisodes

import DGamma.AllPremiseTape
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP4DeletionGenerationScan
import DGamma.CP5CanonicalOccurrenceCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

public export
CE : Nat -> W -> W -> Type
CE = ClosedEpisode Nat () () Void (const ()) names keys

public export
0 LE : Nat -> Type
LE actor = LocatedClosedEpisode Nat () () Void (const ()) names keys actor leftTape

0 installedStep : {first, middle, last : W} -> {n : Nat} ->
  (action : Cmd) -> (tag : RuleTag) -> (checked : checkedApplyAction @{names} @{keys} action first = Just (tag, middle)) ->
  {tail : Transitions middle last} -> installedAt @{names} n first = True ->
  InstalledTrace Nat () () Void (const ()) names keys n tail ->
  InstalledTrace Nat () () Void (const ()) names keys n (MoreTransitions
    (Fired {before = first} {afterState = middle} names keys action tag checked) tail)
installedStep action tag checked {tail} on rest = InstalledStep action tag checked tail on rest

0 beforeConsumer : Transitions cut0 cut5
beforeConsumer = MoreTransitions edge0 $
  MoreTransitions edge1 $
  MoreTransitions edge2 $
  MoreTransitions edge3 $
  MoreTransitions edge4 $
  NoTransitions

0 afterConsumer : Transitions cut18 cut19
afterConsumer = MoreTransitions edge18 $
  NoTransitions

0 insideConsumer : Transitions cut6 cut17
insideConsumer = MoreTransitions edge6 $
  MoreTransitions edge7 $
  MoreTransitions edge8 $
  MoreTransitions edge9 $
  MoreTransitions edge10 $
  MoreTransitions edge11 $
  MoreTransitions edge12 $
  MoreTransitions edge13 $
  MoreTransitions edge14 $
  MoreTransitions edge15 $
  MoreTransitions edge16 $
  NoTransitions

0 installedConsumer : InstalledTrace Nat () () Void (const ()) names keys 1 insideConsumer
installedConsumer =
  installedStep {first = cut6} {middle = cut7} (LAdvance 1) LFinishTag edge6Checked Refl $
  installedStep {first = cut7} {middle = cut8} (LBegin 2) LBeginTag edge7Checked Refl $
  installedStep {first = cut8} {middle = cut9} (OInsert 3 (ChildOf 2) child) OInsertTag edge8Checked Refl $
  installedStep {first = cut9} {middle = cut10} (LAdvance 2) LFinishTag edge9Checked Refl $
  installedStep {first = cut10} {middle = cut11} (ORetire 3) ORetireTag edge10Checked Refl $
  installedStep {first = cut11} {middle = cut12} (ORetire 0) ORetireTag edge11Checked Refl $
  installedStep {first = cut12} {middle = cut13} (ORetire 2) ORetireTag edge12Checked Refl $
  installedStep {first = cut13} {middle = cut14} (LLeave 0) LLeaveTag edge13Checked Refl $
  installedStep {first = cut14} {middle = cut15} (LLeave 1) LLeaveTag edge14Checked Refl $
  installedStep {first = cut15} {middle = cut16} (LLeave 2) LLeaveTag edge15Checked Refl $
  installedStep {first = cut16} {middle = cut17} (LUnload 2) LUnloadTag edge16Checked Refl $
  InstalledEnd Refl

public export
0 closedConsumer : CE 1 cut5 cut18
closedConsumer = MkClosedEpisode cut6 cut17 (MkBeginStep edge5Checked) insideConsumer
  installedConsumer (MkUnloadStep edge17Checked)

public export
0 locatedConsumer : LE 1
locatedConsumer = MkLocatedClosedEpisode cut5 cut18 beforeConsumer closedConsumer afterConsumer Refl

0 closedBodyInTape : {n : Nat} -> (ep : LE n) -> {before, after : W} ->
  (edge : Transition before after) -> OccursIn edge (closedTransitions (locatedEpisode ep)) -> OccursIn edge leftTape
closedBodyInTape ep edge occurs = replace {p = OccursIn edge} (locatedDecomposition ep)
  (occurrenceAppendRight (traceBeforeOpening ep) _ (OccursLater
    (occurrenceAppendLeft (closedTransitions (locatedEpisode ep)) (traceAfterClosing ep) occurs)))

export
0 consumerInTape : {before, after : W} -> (edge : Transition before after) ->
  OccursIn edge (closedTransitions closedConsumer) -> OccursIn edge leftTape
consumerInTape = closedBodyInTape locatedConsumer

0 beforeRegistrar : Transitions cut0 cut7
beforeRegistrar = MoreTransitions edge0 $
  MoreTransitions edge1 $
  MoreTransitions edge2 $
  MoreTransitions edge3 $
  MoreTransitions edge4 $
  MoreTransitions edge5 $
  MoreTransitions edge6 $
  NoTransitions

0 afterRegistrar : Transitions cut17 cut19
afterRegistrar = MoreTransitions edge17 $
  MoreTransitions edge18 $
  NoTransitions

0 insideRegistrar : Transitions cut8 cut16
insideRegistrar = MoreTransitions edge8 $
  MoreTransitions edge9 $
  MoreTransitions edge10 $
  MoreTransitions edge11 $
  MoreTransitions edge12 $
  MoreTransitions edge13 $
  MoreTransitions edge14 $
  MoreTransitions edge15 $
  NoTransitions

0 installedRegistrar : InstalledTrace Nat () () Void (const ()) names keys 2 insideRegistrar
installedRegistrar =
  installedStep {first = cut8} {middle = cut9} (OInsert 3 (ChildOf 2) child) OInsertTag edge8Checked Refl $
  installedStep {first = cut9} {middle = cut10} (LAdvance 2) LFinishTag edge9Checked Refl $
  installedStep {first = cut10} {middle = cut11} (ORetire 3) ORetireTag edge10Checked Refl $
  installedStep {first = cut11} {middle = cut12} (ORetire 0) ORetireTag edge11Checked Refl $
  installedStep {first = cut12} {middle = cut13} (ORetire 2) ORetireTag edge12Checked Refl $
  installedStep {first = cut13} {middle = cut14} (LLeave 0) LLeaveTag edge13Checked Refl $
  installedStep {first = cut14} {middle = cut15} (LLeave 1) LLeaveTag edge14Checked Refl $
  installedStep {first = cut15} {middle = cut16} (LLeave 2) LLeaveTag edge15Checked Refl $
  InstalledEnd Refl

public export
0 closedRegistrar : CE 2 cut7 cut17
closedRegistrar = MkClosedEpisode cut8 cut16 (MkBeginStep edge7Checked) insideRegistrar
  installedRegistrar (MkUnloadStep edge16Checked)

public export
0 locatedRegistrar : LE 2
locatedRegistrar = MkLocatedClosedEpisode cut7 cut17 beforeRegistrar closedRegistrar afterRegistrar Refl

0 recoveryBody : Transitions cut8 cut10
recoveryBody = MoreTransitions edge8 (MoreTransitions edge9 NoTransitions)

public export
0 recoveryPrefix : EpisodePrefix Nat () () Void (const ()) names keys 2 cut7 cut10
recoveryPrefix = MkEpisodePrefix cut8 (MkBeginStep edge7Checked) recoveryBody
  (installedStep {first = cut8} {middle = cut9} (OInsert 3 (ChildOf 2) child) OInsertTag edge8Checked Refl $
   installedStep {first = cut9} {middle = cut10} (LAdvance 2) LFinishTag edge9Checked Refl $
   InstalledEnd Refl)

0 beforeRecovery : Transitions cut0 cut8
beforeRecovery = MoreTransitions edge0 $
  MoreTransitions edge1 $
  MoreTransitions edge2 $
  MoreTransitions edge3 $
  MoreTransitions edge4 $
  MoreTransitions edge5 $
  MoreTransitions edge6 $
  MoreTransitions edge7 $
  NoTransitions

0 afterRecovery : Transitions cut10 cut19
afterRecovery = MoreTransitions edge10 $
  MoreTransitions edge11 $
  MoreTransitions edge12 $
  MoreTransitions edge13 $
  MoreTransitions edge14 $
  MoreTransitions edge15 $
  MoreTransitions edge16 $
  MoreTransitions edge17 $
  MoreTransitions edge18 $
  NoTransitions

0 recoveryDecomposition : appendTransitions beforeRecovery (appendTransitions recoveryBody afterRecovery) = leftTape
recoveryDecomposition = Refl

export
0 recoveryInTape : {before, after : W} -> (edge : Transition before after) ->
  OccursIn edge recoveryBody -> OccursIn edge leftTape
recoveryInTape edge occurs = replace {p = OccursIn edge} recoveryDecomposition
  (occurrenceAppendRight beforeRecovery _ (occurrenceAppendLeft recoveryBody afterRecovery occurs))

public export
registrarChild : RegistrationGeneration Nat
registrarChild = MkRegistrationGeneration 3 8

public export
liveBeforeRegistrar : GenerationEnvironment Nat
liveBeforeRegistrar = [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 1), (2, MkRegistrationGeneration 2 2)]

export
0 registrarScan : GenerationTraceScan names 0 [] (traceBeforeOpening locatedRegistrar) 7 liveBeforeRegistrar
registrarScan = generationScan (scanGenerations names 0 [] beforeRegistrar)

public export
0 registrarSegment : Transitions cut7 cut17
registrarSegment = MoreTransitions (beginTransition (closedOpening closedRegistrar)) (closedTransitions closedRegistrar)

0 afterChild : Transitions cut9 cut17
afterChild = MoreTransitions edge9 $
  MoreTransitions edge10 $
  MoreTransitions edge11 $
  MoreTransitions edge12 $
  MoreTransitions edge13 $
  MoreTransitions edge14 $
  MoreTransitions edge15 $
  MoreTransitions edge16 $
  NoTransitions

0 childBorn : LocatedActionOccurrence (OInsert 3 (ChildOf 2) child) registrarSegment
childBorn = MkLocatedActionOccurrence cut8 cut9 (MoreTransitions edge7 NoTransitions) edge8 afterChild Refl Refl

0 birthSite : (i, n : Nat) -> rawInsertionNameAt Nat () () Void (const ()) i registrarSegment = Just n -> (n = 3, i = 1)
birthSite 0 _ Refl impossible
birthSite 1 _ Refl = (Refl, Refl)
birthSite 2 _ Refl impossible
birthSite 3 _ Refl impossible
birthSite 4 _ Refl impossible
birthSite 5 _ Refl impossible
birthSite 6 _ Refl impossible
birthSite 7 _ Refl impossible
birthSite 8 _ Refl impossible
birthSite 9 _ Refl impossible
birthSite (S (S (S (S (S (S (S (S (S (S _)))))))))) _ Refl impossible

export
0 registeredDuring : RegisteredGenerationsDuring 2 7 [registrarChild] registrarSegment
registeredDuring = (born, exhaustive)
  where
    0 born : (g : RegistrationGeneration Nat) -> Elem g [registrarChild] ->
      GeneratedDuring Nat () () Void (const ()) 2 7 registrarSegment g
    born _ Here = MkGeneratedDuring 3 child childBorn Refl (ActionOccursLater edge9 _ (ActionOccursHere edge10 _ Refl))
    born _ (There later) = absurd later

    0 exhaustive : (n : Nat) -> (c : Component () (const ()) () Void) ->
      (at : LocatedActionOccurrence (OInsert n (ChildOf 2) c) registrarSegment) ->
      Elem (MkRegistrationGeneration n (7 + locatedActionOrdinal at)) [registrarChild]
    exhaustive n c at = case birthSite (locatedActionOrdinal at) n
      (rawInsertionNameAtLocated Nat () () Void (const ()) registrarSegment n (ChildOf 2) c at) of
        (sameName, sameSite) => replace {p = \g => Elem g [registrarChild]}
          (sym (cong2 (\nm, site => MkRegistrationGeneration nm (7 + site)) sameName sameSite)) Here

0 openingOccurs : {n : Nat} -> (ep : LE n) -> OccursIn (beginTransition (closedOpening (locatedEpisode ep))) leftTape
openingOccurs ep = replace {p = OccursIn (beginTransition (closedOpening (locatedEpisode ep)))}
  (locatedDecomposition ep) (occurrenceAppendRight (traceBeforeOpening ep) _ OccursHere)

isOpening : Cmd -> Bool
isOpening (LBegin _) = True
isOpening _ = False

noProvisionAt : Maybe Actor -> Bool
noProvisionAt Nothing = True
noProvisionAt (Just f) = null (dependencies (componentProvisions (fiberComponent f)))

noRegistrarProvision : W -> Bool
noRegistrarProvision state = noProvisionAt (lookupFiber @{names} 2 (registry state))

0 openingChecks : {first, last : W} -> Transitions first last -> Bool
openingChecks NoTransitions = True
openingChecks (MoreTransitions {middle} edge rest) =
  (not (isOpening (transitionAction edge)) || noRegistrarProvision middle) && openingChecks rest

0 bothTrue : (l, r : Bool) -> (l && r) = True -> (l = True, r = True)
bothTrue False _ Refl impossible
bothTrue True _ ok = (Refl, ok)

0 noMember : (ks : List ()) -> null ks = True -> (k : ()) -> Elem k ks -> Void
noMember [] _ _ m = absurd m
noMember (_ :: _) Refl _ _ impossible

0 openingRead : {first, last, before, after : W} -> (tape : Transitions first last) ->
  openingChecks tape = True -> (edge : Transition before after) -> OccursIn edge tape ->
  isOpening (transitionAction edge) = True -> noRegistrarProvision after = True
openingRead (MoreTransitions {middle} head tail) ok head OccursHere opening =
  let yes = fst (bothTrue (not (isOpening (transitionAction head)) || noRegistrarProvision middle) (openingChecks tail) ok) in
  replace {p = \b => (not b || noRegistrarProvision middle) = True} opening yes
openingRead (MoreTransitions {middle} head tail) ok edge (OccursLater later) opening =
  openingRead tail (snd (bothTrue (not (isOpening (transitionAction head)) || noRegistrarProvision middle) (openingChecks tail) ok))
    edge later opening

0 openingChecksLeft : openingChecks leftTape = True
openingChecksLeft = Refl

0 absentProvision : (state : W) -> noRegistrarProvision state = True ->
  (f : Actor) -> lookupFiber @{names} 2 (registry state) = Just f ->
  (k : ()) -> Elem k (dependencies (componentProvisions (fiberComponent f))) -> Void
absentProvision state clean f found k member =
  noMember _ (replace {p = \seen => noProvisionAt seen = True} found clean) k member

export
0 noRegistrarDependentClose : NoDependentClosingEpisode {keyEq = keys} {nameEq = names} 2 leftTape
noRegistrarDependentClose _ ep (MkPrecedenceEdge k f _ at _ provides _) =
  absentProvision (closedStartState (locatedEpisode ep))
    (openingRead leftTape openingChecksLeft (beginTransition (closedOpening (locatedEpisode ep)))
      (openingOccurs ep) Refl) f at k provides

notChild : Maybe (RegistrationGeneration Nat) -> Bool
notChild (Just (MkRegistrationGeneration 3 _)) = False
notChild _ = True

noChildOpening : Nat -> GenerationEnvironment Nat -> Cmd -> Bool
noChildOpening ordinal live action = not (isOpening action) || notChild (actionGenerationAt @{names} ordinal live action)

0 childOpeningChecks : {first, last : W} -> Nat -> GenerationEnvironment Nat -> Transitions first last -> Bool
childOpeningChecks _ _ NoTransitions = True
childOpeningChecks ordinal live (MoreTransitions edge tail) =
  noChildOpening ordinal live (transitionAction edge) &&
    childOpeningChecks (S ordinal) (advanceGenerationEnvironment @{names} ordinal (transitionAction edge) live) tail

0 forbidChild : (ordinal : Nat) -> (live : GenerationEnvironment Nat) -> (action : Cmd) ->
  noChildOpening ordinal live action = True -> IsBeginAction action ->
  GenerationOwnedActor names [registrarChild] ordinal live action -> Void
forbidChild ordinal live (LBegin _) ok ItIsLBegin (_ ** (found, member)) = case member of
  Here => absurd (replace {p = \m => notChild m = True} found ok)
  There later => absurd later

0 noChildFromCheck : {first, last : W} -> (ordinal : Nat) -> (live : GenerationEnvironment Nat) ->
  (tape : Transitions first last) -> childOpeningChecks ordinal live tape = True ->
  NoRegisteredEpisode names [registrarChild] ordinal live tape
noChildFromCheck _ _ NoTransitions _ = NoRegisteredEpisodeEnd
noChildFromCheck ordinal live (MoreTransitions edge tail) ok =
  case bothTrue (noChildOpening ordinal live (transitionAction edge))
    (childOpeningChecks (S ordinal) (advanceGenerationEnvironment @{names} ordinal (transitionAction edge) live) tail) ok of
    (headOK, tailOK) => NoRegisteredEpisodeStep edge tail (forbidChild ordinal live (transitionAction edge) headOK)
      (noChildFromCheck (S ordinal) (advanceGenerationEnvironment @{names} ordinal (transitionAction edge) live) tail tailOK)

export
0 childNeverBegins : NoRegisteredEpisode names [registrarChild] 0 [] leftTape
childNeverBegins = noChildFromCheck 0 [] leftTape Refl
