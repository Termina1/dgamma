module DGamma.R220NormalFormTape

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5GuardLegalPhysical
import DGamma.Metatheory
import DGamma.Core
import DGamma.Unified
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R174O17ProvisionProtocol
import DGamma.R213ProvisionSource
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220NormalFormAlphabet
import DGamma.R220NormalFormPriority
import DGamma.R220OrderFreeInputs
import DGamma.Section3Example
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

private
PairRegistry : Type
PairRegistry = Registry Nat ToyKey ToyValue ToyRuntime String

private
PairFiber : Type
PairFiber = Fiber Nat ToyKey ToyValue ToyRuntime String

private
state : PairRegistry -> PairState
state = MkSystemState (MkToyRuntime False False)

private
insert : Nat -> PairFiber -> PairRegistry -> PairRegistry
insert n fiber rows = case setFresh @{pairNames} n fiber rows of
  Nothing => rows
  Just applied => coeffectAfter applied

private
replaceAt : Nat -> PairFiber -> PairRegistry -> PairRegistry
replaceAt = replaceBinding @{pairNames}

private
erase : Nat -> PairRegistry -> PairRegistry
erase = deleteBinding @{pairNames}

private
transientRoot : PairFiber
transientRoot = freshFiber providerComponent Root

private
initialRows : PairRegistry
initialRows = registry (r213PairCut 2)

private
rootBorn : Nat -> PairRegistry
rootBorn n = insert n transientRoot initialRows

private
rootRetired : Nat -> PairRegistry
rootRetired n = replaceAt n (retireFiber transientRoot) (rootBorn n)

private
parent : PairFiber
parent = freshFiber r174ProvisionParent Root

private
reloading : PairFiber
reloading = setFiberLifecycle parent (Reloading [r174ProvisionParentStep] id EmptyView)

private
active : PairFiber
active = setFiberRuntime parent (restrictOwnedPreservingOrder @{pairKeys} toyEmptySpec emptyContext)
  (Active (pushLocalUndo @{pairKeys} toyEmptySpec id id) EmptyView)

private
openParent : Nat -> PairRegistry -> PairRegistry
openParent n = replaceAt n reloading

private
childOf : Nat -> PairFiber
childOf n = freshFiber providerComponent (ChildOf n)

private
childBorn : Nat -> Nat -> PairRegistry -> PairRegistry
childBorn p n rows = insert n (childOf p) (openParent p rows)

private
childRetired : Nat -> Nat -> PairRegistry -> PairRegistry
childRetired p n rows = replaceAt n (retireFiber (childOf p)) (childBorn p n rows)

private
childReleased : Nat -> Nat -> PairRegistry -> PairRegistry
childReleased p n rows = erase n (childRetired p n rows)

private
finishedFirst : PairRegistry
finishedFirst = replaceAt 4 active (childReleased 4 5 initialRows)

private
0 root6 : LicensedActions r174ProvisionProtocol pairNames pairKeys (r213PairCut 2) (r213PairCut 2)
root6 = LicensedHead {next = state (rootBorn 6)} (OInsert 6 Root providerComponent) OInsertTag Refl (1 ** Refl)
  (LicensedHead {next = state (rootRetired 6)} (ORetire 6) ORetireTag Refl ()
    (LicensedHead (ORemove 6) ORemoveTag Refl () LicensedEnd))

private
0 root2 : LicensedActions r174ProvisionProtocol pairNames pairKeys (r213PairCut 2) (r213PairCut 2)
root2 = LicensedHead {next = state (rootBorn 2)} (OInsert 2 Root providerComponent) OInsertTag Refl (1 ** Refl)
  (LicensedHead {next = state (rootRetired 2)} (ORetire 2) ORetireTag Refl ()
    (LicensedHead (ORemove 2) ORemoveTag Refl () LicensedEnd))

private
0 activate4 : LicensedActions r174ProvisionProtocol pairNames pairKeys (r213PairCut 2) (state finishedFirst)
activate4 = LicensedHead {next = state (openParent 4 initialRows)} (LBegin 4) LBeginTag Refl ()
  (LicensedHead {next = state (childBorn 4 5 initialRows)} (OInsert 5 (ChildOf 4) providerComponent) OInsertTag Refl
    (r213YieldAt 4 (state (openParent 4 initialRows)) Refl)
    (LicensedHead {next = state (childRetired 4 5 initialRows)} (ORetire 5) ORetireTag Refl ()
      (LicensedHead {next = state (childReleased 4 5 initialRows)} (ORemove 5) ORemoveTag Refl ()
        (LicensedHead (LAdvance 4) LFinishTag Refl () LicensedEnd))))

private
0 activate0 : LicensedActions r174ProvisionProtocol pairNames pairKeys (state finishedFirst) (r213PairCut 18)
activate0 = LicensedHead {next = state (openParent 0 finishedFirst)} (LBegin 0) LBeginTag Refl ()
  (LicensedHead {next = state (childBorn 0 1 finishedFirst)} (OInsert 1 (ChildOf 0) providerComponent) OInsertTag Refl
    (r213YieldAt 0 (state (openParent 0 finishedFirst)) Refl)
    (LicensedHead {next = state (childRetired 0 1 finishedFirst)} (ORetire 1) ORetireTag Refl ()
      (LicensedHead {next = state (childReleased 0 1 finishedFirst)} (ORemove 1) ORemoveTag Refl ()
        (LicensedHead (LAdvance 0) LFinishTag Refl () LicensedEnd))))

||| The two root reservations really loop at the common two-root cut. The
||| generated registrations and their retire/remove controls still occur
||| *inside* their respective checked Reloading intervals, not before Begin.
||| No endpoint equality is inferred merely from lists: the reached state
||| is exactly the indexed original AB endpoint.
public export
0 licensedPairNormalPlan : LicensedActions r174ProvisionProtocol pairNames pairKeys (r213PairCut 0) (r213PairCut 18)
licensedPairNormalPlan = licensedAppend r213PairPrefix (licensedAppend root6 (licensedAppend root2
  (licensedAppend activate4 activate0)))

public export
pairNormalActions : List PairAction
pairNormalActions =
  [ OInsert 4 Root r174ProvisionParent, OInsert 0 Root r174ProvisionParent
  , OInsert 6 Root providerComponent, ORetire 6, ORemove 6
  , OInsert 2 Root providerComponent, ORetire 2, ORemove 2
  , LBegin 4, OInsert 5 (ChildOf 4) providerComponent, ORetire 5, ORemove 5, LAdvance 4
  , LBegin 0, OInsert 1 (ChildOf 0) providerComponent, ORetire 1, ORemove 1, LAdvance 0
  ]

private
0 planActions : {0 start, end : PairState} -> LicensedActions r174ProvisionProtocol pairNames pairKeys start end -> List PairAction
planActions LicensedEnd = []
planActions (LicensedHead action _ _ _ rest) = action :: planActions rest

private
0 planCanonical : {0 start, end : PairState} -> (plan : LicensedActions r174ProvisionProtocol pairNames pairKeys start end) ->
  CanonicalWord pairNames pairKeys (planActions plan) (licensedTrace plan)
planCanonical LicensedEnd = WordEnd
planCanonical (LicensedHead action tag fires _ rest) = WordStep action tag fires (licensedTrace rest) (planCanonical rest)

||| The canonical-word witness is projected at the plan producer, so no
||| module has to elaborate a second evaluator run to authenticate its list.
export
0 licensedPairPlanWord : CanonicalWord pairNames pairKeys pairNormalActions (licensedTrace licensedPairNormalPlan)
licensedPairPlanWord = planCanonical licensedPairNormalPlan

export
0 licensedPairPlanSafe : cursorWordSafe licensedPairPlanWord = True
licensedPairPlanSafe = Refl

export
0 licensedPairPlanDiscipline : RegistrationDiscipline r174ProvisionProtocol pairNames (licensedTrace licensedPairNormalPlan)
licensedPairPlanDiscipline = checkedLicensedDiscipline licensedPairNormalPlan Refl

export
0 licensedPairPlanTotal : TraceComponentsTotal pairNames pairKeys (licensedTrace licensedPairNormalPlan)
licensedPairPlanTotal = positive (checkTraceComponentsTotal pairNames pairKeys (licensedTrace licensedPairNormalPlan)) Refl
  where
    0 positive : (test : Maybe (TraceComponentsTotal pairNames pairKeys (licensedTrace licensedPairNormalPlan))) ->
      isJust test = True -> TraceComponentsTotal pairNames pairKeys (licensedTrace licensedPairNormalPlan)
    positive Nothing Refl impossible
    positive (Just totality) _ = totality

||| Only a child's entry can depend on the catalog, and the actual yield in
||| this fixture has tag zero. All other slots are trivially annotated.
public export
0 ZeroTagEntry : (action : PairAction) -> ActionCatalogEntries r174ProvisionProtocol action -> Type
ZeroTagEntry (OInsert _ (ChildOf _) _) allowed = Elem 0 (map catalogTag allowed)
ZeroTagEntry _ _ = Unit

public export
0 ZeroTagEntries : (actions : List PairAction) -> WordCatalogEntries r174ProvisionProtocol actions -> Type
ZeroTagEntries [] _ = Unit
ZeroTagEntries (action :: rest) entries = (ZeroTagEntry action (fst entries), ZeroTagEntries rest (snd entries))

private
0 LicensesApproved : {0 start, end : PairState} ->
  (plan : LicensedActions r174ProvisionProtocol pairNames pairKeys start end) ->
  WordCatalogEntries r174ProvisionProtocol (planActions plan) -> Type
LicensesApproved LicensedEnd _ = Unit
LicensesApproved (LicensedHead {first} action _ _ actual rest) entries =
  (ActualTagApproved r174ProvisionProtocol pairNames action {cut = first} (fst entries) actual, LicensesApproved rest (snd entries))

private
0 exactTags : {0 start, end : PairState} ->
  (plan : LicensedActions r174ProvisionProtocol pairNames pairKeys start end) ->
  (catalogue : WordCatalogEntries r174ProvisionProtocol (planActions plan)) -> LicensesApproved plan catalogue ->
  WordTagsApproved r174ProvisionProtocol (planCanonical plan) catalogue
exactTags LicensedEnd _ _ = ()
exactTags {end} (LicensedHead {first} {next} action tag fires actual rest) entries approved = unpack entries approved
  where
    0 unpack : (both : (ActionCatalogEntries r174ProvisionProtocol action, WordCatalogEntries r174ProvisionProtocol (planActions rest))) ->
      (ActualTagApproved r174ProvisionProtocol pairNames action {cut = first} (fst both) actual, LicensesApproved rest (snd both)) ->
      WordTagsApproved r174ProvisionProtocol (planCanonical {start = first} {end}
        (LicensedHead {protocol = r174ProvisionProtocol} {nameEq = pairNames} {keyEq = pairKeys}
          {first} {next} {last = end} action tag fires actual rest)) both
    unpack (_, others) (here, later) = (actual ** (here, exactTags rest others later))

private
0 actualTag : {0 cut : PairState} -> (action : PairAction) ->
  RegistrationStepProvenance r174ProvisionProtocol pairNames action cut -> Nat
actualTag (OInsert _ (ChildOf _) _) actual = yieldTag actual
actualTag _ _ = 0

private
0 approveZero : {0 cut : PairState} -> (action : PairAction) ->
  (actual : RegistrationStepProvenance r174ProvisionProtocol pairNames action cut) ->
  (permits : ActionCatalogEntries r174ProvisionProtocol action) ->
  actualTag {cut} action actual = 0 -> ZeroTagEntry action permits ->
  ActualTagApproved r174ProvisionProtocol pairNames action {cut} permits actual
approveZero (OInsert _ (ChildOf _) _) actual permits zero present =
  replace {p = \tag => Elem tag (map catalogTag permits)} (sym zero) present
approveZero (OInsert _ Root _) _ _ _ _ = ()
approveZero (ORetire _) _ _ _ _ = ()
approveZero (ORemove _) _ _ _ _ = ()
approveZero (LBegin _) _ _ _ _ = ()
approveZero (LAdvance _) _ _ _ _ = ()
approveZero (LLeave _) _ _ _ _ = ()
approveZero (LDivert _) _ _ _ _ = ()
approveZero (LUnload _) _ _ _ _ = ()

private
0 allPlanTags : {0 start, end : PairState} -> LicensedActions r174ProvisionProtocol pairNames pairKeys start end -> List Nat
allPlanTags LicensedEnd = []
allPlanTags (LicensedHead {first} action _ _ actual rest) = actualTag {cut = first} action actual :: allPlanTags rest

private
0 allZero : List Nat -> Bool
allZero [] = True
allZero (0 :: rest) = allZero rest
allZero (S _ :: _) = False

private
0 allZeroHead : (tag : Nat) -> (tail : List Nat) -> allZero (tag :: tail) = True -> (tag = 0, allZero tail = True)
allZeroHead 0 tail good = (Refl, good)
allZeroHead (S _) _ Refl impossible

private
0 assembleApprovals : {0 start, end : PairState} ->
  (plan : LicensedActions r174ProvisionProtocol pairNames pairKeys start end) -> allZero (allPlanTags plan) = True ->
  (entries : WordCatalogEntries r174ProvisionProtocol (planActions plan)) -> ZeroTagEntries (planActions plan) entries -> LicensesApproved plan entries
assembleApprovals LicensedEnd _ _ _ = ()
assembleApprovals (LicensedHead {first} action _ _ actual rest) zero both approved =
  case allZeroHead (actualTag {cut = first} action actual) (allPlanTags rest) zero of
    (here, later) => (approveZero {cut = first} action actual (fst both) here (fst approved),
      assembleApprovals rest later (snd both) (snd approved))

||| The two concrete child source licenses use tag zero at their checked
||| cuts. This works for any annotations containing that tag.
export
0 licensedPairPlanTags : (entries : WordCatalogEntries r174ProvisionProtocol pairNormalActions) ->
  ZeroTagEntries pairNormalActions entries -> WordTagsApproved r174ProvisionProtocol licensedPairPlanWord entries
licensedPairPlanTags entries approved = exactTags licensedPairNormalPlan entries
  (assembleApprovals licensedPairNormalPlan Refl entries approved)

public export
pairLiteralRootWord : List PairAction
pairLiteralRootWord =
  [ OInsert 4 Root r174ProvisionParent, OInsert 0 Root r174ProvisionParent
  , OInsert 6 Root providerComponent, ORetire 6, ORemove 6
  , OInsert 2 Root providerComponent, ORetire 2, ORemove 2
  ]

||| Classification at the reached cuts excludes all generated controls,
||| including those moved to the earlier Reloading interval.
export
0 licensedPairPlanRoots : rootProjection pairNames (licensedTrace licensedPairNormalPlan) = pairLiteralRootWord
licensedPairPlanRoots = Refl

||| Perform just the eighteen local audits of the certified route. At the
||| two Begin cuts, both cheaper child controls lack a resident child and
||| the cheaper child registration lacks a Reloading parent.
export
0 licensedPairPrefixAudit : prefixAudit pairRank pairLabel pairNormalDomain pairNormalIDs licensedPairPlanWord = True
licensedPairPrefixAudit = Refl

export
0 licensedPairLabelReadback : physicalActionTags (licensedTrace licensedPairNormalPlan) = zip pairNormalActions
  [OInsertTag, OInsertTag, OInsertTag, ORetireTag, ORemoveTag, OInsertTag, ORetireTag, ORemoveTag,
   LBeginTag, OInsertTag, ORetireTag, ORemoveTag, LFinishTag, LBeginTag, OInsertTag, ORetireTag, ORemoveTag, LFinishTag]
licensedPairLabelReadback = Refl

||| Read the slots at their literal R214 source positions, before any
||| guard-ranking or movement of the two transient root reservations.
public export
pairABSeedIDs : List Nat
pairABSeedIDs = [0,1,14,13,10,15,11,2,3,4,16,12,8,17,9,5,6,7]

export
0 licensedABSeedWord : CanonicalWord pairNames pairKeys (map pairLabel pairABSeedIDs) pairAB
licensedABSeedWord = planCanonical r213PairPlan

export
0 licensedABSeedTags : (entries : WordCatalogEntries r174ProvisionProtocol (map pairLabel pairABSeedIDs)) ->
  ZeroTagEntries (map pairLabel pairABSeedIDs) entries -> WordTagsApproved r174ProvisionProtocol licensedABSeedWord entries
licensedABSeedTags entries approved = exactTags r213PairPlan entries (assembleApprovals r213PairPlan Refl entries approved)

export
0 licensedABSeedSafe : cursorWordSafe licensedABSeedWord = True
licensedABSeedSafe = Refl
