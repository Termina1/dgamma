module DGamma.CP5CanonicalBilateralApproval

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalBilateralCatalogue
import DGamma.CP5CanonicalCatalogueTagSet
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalLogicalSites
import DGamma.CP5CanonicalNativeTag
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalReducedRoster
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R9LocatedBirthDiscipline
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5UniqueRawNameDeletion
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

private
0 wordApprovalFromBirths : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {trace : Transitions initial end} ->
  (label : Nat -> Action name key value world error) -> (permit : (i : Nat) -> ActionCatalogEntries protocol (label i)) ->
  (ids : List Nat) -> (word : CanonicalWord ne ke (map label ids) trace) -> RegistrationDiscipline protocol ne trace ->
  ((i : Nat) -> Elem i ids -> (child, parent : name) -> (component : Component key value world error) ->
    (shape : label i = OInsert child (ChildOf parent) component) ->
    (birth : LocatedGeneratedRegistration child parent component trace) ->
    (actual : ParentRegistrationYield protocol ne parent component (registrationBefore birth)) ->
    ActualTagApproved protocol ne (OInsert child (ChildOf parent) component)
      {cut = registrationBefore birth} (replace {p = ActionCatalogEntries protocol} shape (permit i)) actual) ->
  WordTagsApproved protocol word (readWordCatalog {protocol} label permit ids)
wordApprovalFromBirths {name} {key} {world} {error} {value} {protocol} {ne} {ke} {initial} {end} {trace} label permit ids word disc allow =
  build ids word disc NoTransitions Refl (\_, at => at)
  where
    0 build : {cut : SystemState name key value world error} -> {remaining : Transitions cut end} ->
      (suffix : List Nat) -> (native : CanonicalWord ne ke (map label suffix) remaining) -> RegistrationDiscipline protocol ne remaining ->
      (prior : Transitions initial cut) -> appendTransitions prior remaining = trace ->
      ((i : Nat) -> Elem i suffix -> Elem i ids) -> WordTagsApproved protocol native (readWordCatalog {protocol} label permit suffix)
    build [] WordEnd RegistrationDisciplineEnd prior split readID = ()
    build {cut} (i :: more) (WordStep {middle} _ tag checked rest next) (RegistrationDisciplineStep _ _ current later) prior split readID =
      case atHead (label i) Refl current of
        (actual ** approved) => (actual ** (approved, build more next later (appendTransitions prior (MoreTransitions currentEdge NoTransitions))
          (trans (appendTransitionsAssociative prior (MoreTransitions currentEdge NoTransitions) rest) split) (\n, at => readID n (There at))))
      where
        0 currentEdge : Transition cut middle
        currentEdge = Fired ne ke (label i) tag checked

        0 atHead : (action : Action name key value world error) -> (same : label i = action) ->
          RegistrationStepDiscipline protocol ne action cut rest ->
          (actual : RegistrationStepProvenance protocol ne action cut **
            ActualTagApproved protocol ne action {cut} (replace {p = ActionCatalogEntries protocol} same (permit i)) actual)
        atHead (OInsert a Root c) same orig = (orig ** ())
        atHead (OInsert a (ChildOf p) c) same (orig, _) = (orig ** allow i (readID i Here) a p c same
          (MkLocatedGeneratedRegistration cut middle prior currentEdge rest same split) orig)
        atHead (ORetire _) _ _ = (() ** ())
        atHead (ORemove _) _ _ = (() ** ())
        atHead (LBegin _) _ _ = (() ** ())
        atHead (LAdvance _) _ _ = (() ** ())
        atHead (LDivert _) _ _ = (() ** ())
        atHead (LLeave _) _ _ = (() ** ())
        atHead (LUnload _) _ _ = (() ** ())

private
0 rootProjectionNoChild : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  {first, end : SystemState name key value world error} -> (tape : Transitions first end) ->
  (child, parent : name) -> (component : Component key value world error) ->
  Not (Elem (OInsert child (ChildOf parent) component) (rootProjection ne tape))
rootProjectionNoChild ne NoTransitions child parent component = uninhabited
rootProjectionNoChild ne (MoreTransitions {first} step rest) child parent component with (rootCommand ne first (transitionAction step)) proof seenRoot
  rootProjectionNoChild ne (MoreTransitions step rest) child parent component | False = rootProjectionNoChild ne rest child parent component
  rootProjectionNoChild ne (MoreTransitions {first} step rest) child parent component | True = reject (transitionAction step) seenRoot
    where
      0 reject : (action : Action name key value world error) -> rootCommand ne first action = True ->
        Not (Elem (OInsert child (ChildOf parent) component) (action :: rootProjection ne rest))
      reject _ yes Here = absurd yes
      reject _ yes (There later) = rootProjectionNoChild ne rest child parent component later

private
0 onlyRegistrationRole : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  {first, end : SystemState name key value world error} -> (trace : Transitions first end) ->
  {child, parent : name} -> {component : Component key value world error} -> {role : SlotRole name} ->
  NativeRosterShape (rootProjection ne trace) role (OInsert child (ChildOf parent) component) ->
  (pos : Nat ** role = RegistrationSlot parent pos)
onlyRegistrationRole ne trace {child} {parent} {component} (NativeRootSlot member) = void (rootProjectionNoChild ne trace child parent component member)
onlyRegistrationRole ne trace (NativeBirthSlot {site}) = (site ** Refl)

public export
0 PackedCatalogueCell : {key, world, error : Type} -> {value : key -> Type} ->
  (name : Type) -> RegistrationProtocol key value world error -> Type
PackedCatalogueCell {key} {world} {error} {value} name protocol =
  (action : Action name key value world error ** ActionCatalogEntries protocol action)

private
0 packCast : {name, key, world, error : Type} -> {value : key -> Type} -> {protocol : RegistrationProtocol key value world error} ->
  {first, later : Action name key value world error} -> (same : first = later) -> (entries : ActionCatalogEntries protocol first) ->
  the (PackedCatalogueCell name protocol) (first ** entries) = (later ** replace {p = ActionCatalogEntries protocol} same entries)
packCast Refl entries = Refl

||| Read one reached birth's cell, using its physical ID and its registration
||| role. Both casts are in the exact component of the reached slot.
export
0 bilateralChildSlotCell : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (redL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (redR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) ->
  (exact : commonGuardSlots ne roster = first :: rest) -> (i : Nat) -> Elem i (numberSlots 0 (length (first :: rest))) ->
  {child, parent : name} -> {component : Component key value world error} -> slotLabel first rest i = OInsert child (ChildOf parent) component ->
  (event : RegistrationEvent name key world error value ** at : Elem event (rightChronology (retainedBirthChronologies (orchestrationSlots roster))) **
    the (PackedCatalogueCell name protocol) (slotLabel first rest i ** catalogueAtID protocol first rest
      (replace {p = \slots => WordCatalogEntries protocol (map slotAction slots)} exact (bilateralReductionCatalogue ne roster cap redL redR)) i) =
    (OInsert (eventChild event) (ChildOf (eventParent event)) (eventComponent event) **
      bilateralReductionBirthEntries (orchestrationSlots roster) cap redL redR event at))
bilateralChildSlotCell {name} {key} {world} {error} {value} ne {ke} {protocol} {right} roster cap redL redR first rest exact i inRange {parent} shape =
  case readNumberedSlot (first :: rest) i inRange of
    (row ** (_, found)) => atSite row (slotLookupSite (first :: rest) i found) (slotLabelPresent first rest i row found)
  where
    0 permits : (event : RegistrationEvent name key world error value) -> Elem event (rightChronology (retainedBirthChronologies (orchestrationSlots roster))) ->
      List (CatalogEntry protocol (eventComponent event))
    permits = bilateralReductionBirthEntries (orchestrationSlots roster) cap redL redR

    0 base : WordCatalogEntries protocol (map slotAction (commonGuardSlots ne roster))
    base = bilateralReductionCatalogue ne roster cap redL redR

    0 earliest : {position : Nat} -> {row : GuardSlot name key world error value} ->
      (member : Elem row (commonGuardSlots ne roster)) -> (role : slotRole row = RegistrationSlot parent position) ->
      (event : RegistrationEvent name key world error value ** at : Elem event (rightChronology (retainedBirthChronologies (orchestrationSlots roster))) **
        the (PackedCatalogueCell name protocol) (slotAction row ** catalogueAtMember {protocol} (commonGuardSlots ne roster) base member) =
          (OInsert (eventChild event) (ChildOf (eventParent event)) (eventComponent event) ** permits event at))
    earliest {position} {row} member role = case commonGuardBirthPermitReadback ne roster permits member parent position role of
      (event ** at ** label ** reads) => (event ** at ** trans
        (cong (\table => (slotAction row ** catalogueAtMember {protocol} (commonGuardSlots ne roster) table member))
          (bilateralCatalogueDefinition ne roster cap redL redR))
        (trans (cong (\c => (slotAction row ** c)) reads) (sym (packCast (sym label) (permits event at)))))

    0 switch : {position : Nat} -> (rows : List (GuardSlot name key world error value)) -> (eq : commonGuardSlots ne roster = rows) ->
      {row : GuardSlot name key world error value} -> (member : Elem row rows) -> (role : slotRole row = RegistrationSlot parent position) ->
      (event : RegistrationEvent name key world error value ** at : Elem event (rightChronology (retainedBirthChronologies (orchestrationSlots roster))) **
        the (PackedCatalogueCell name protocol) (slotAction row ** catalogueAtMember {protocol} rows
          (replace {p = \slots => WordCatalogEntries protocol (map slotAction slots)} eq base) member) =
          (OInsert (eventChild event) (ChildOf (eventParent event)) (eventComponent event) ** permits event at))
    switch _ Refl member role = earliest member role

    0 table : WordCatalogEntries protocol (map slotAction (first :: rest))
    table = replace {p = \slots => WordCatalogEntries protocol (map slotAction slots)} exact base

    0 output : Type
    output = (event : RegistrationEvent name key world error value ** at : Elem event (rightChronology (retainedBirthChronologies (orchestrationSlots roster))) **
      the (PackedCatalogueCell name protocol) (slotLabel first rest i ** catalogueAtID protocol first rest table i) =
      (OInsert (eventChild event) (ChildOf (eventParent event)) (eventComponent event) ** permits event at))

    0 atSite : (row : GuardSlot name key world error value) -> (site : WordSite i (first :: rest) row) ->
      slotLabel first rest i = slotAction row -> output
    atSite row site actual = case onlyRegistrationRole ne right (replace {p = NativeRosterShape (rootProjection ne right) (slotRole row)}
        (trans (sym actual) shape) (nativeRosterShape ne roster (replace {p = Elem row} (sym exact) (siteInWord site)))) of
      (pos ** role) => case switch (first :: rest) exact (siteInWord site) role of
        (event ** at ** cell) => (event ** at ** trans (packCast (slotLabelPresent first rest i row (siteSlotLookup site)) (catalogueAtID protocol first rest table i))
          (trans (cong (\entries => (slotAction row ** entries)) (indexedCatalogueAtSite protocol first rest table site)) cell))

private
0 childCellTags : {name, key, world, error : Type} -> {value : key -> Type} -> {protocol : RegistrationProtocol key value world error} ->
  PackedCatalogueCell name protocol -> List Nat
childCellTags (OInsert _ (ChildOf _) _ ** entries) = map catalogTag entries
childCellTags _ = []

private
0 childLabelParent : {name, key, world, error : Type} -> {value : key -> Type} ->
  {actorL, actorR, parentL, parentR : name} -> {componentL, componentR : Component key value world error} ->
  OInsert actorL (ChildOf parentL) componentL = OInsert actorR (ChildOf parentR) componentR -> parentL = parentR
childLabelParent Refl = Refl

||| The independently tabulated bilateral table already licenses every
||| child birth at its actual reduced source cut. The extra decoder merge
||| does not introduce a schedule-dependent permit.
export
0 bilateralDecodedSourceApproved : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (redL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (redR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) ->
  (exact : commonGuardSlots ne roster = first :: rest) -> (ids : List Nat) -> Reorders (numberSlots 0 (length (first :: rest))) ids ->
  (word : CanonicalWord ne ke (map (slotLabel first rest) ids) (reducedTrace redR)) ->
  WordTagsApproved protocol word (readWordCatalog {protocol} (slotLabel first rest) (catalogueAtID protocol first rest
    (replace {p = \slots => WordCatalogEntries protocol (map slotAction slots)} exact (bilateralReductionCatalogue ne roster cap redL redR))) ids)
bilateralDecodedSourceApproved {name} {key} {world} {error} {value} ne {ke} {protocol} {inputs} roster cap redL redR first rest exact ids reordered word =
  wordApprovalFromBirths (slotLabel first rest) permits ids word (replayDiscipline (chainReplayCapital (reducedPremises redR))) allow
  where
    0 permits : (i : Nat) -> ActionCatalogEntries protocol (slotLabel first rest i)
    permits = catalogueAtID protocol first rest (replace {p = \slots => WordCatalogEntries protocol (map slotAction slots)} exact
      (bilateralReductionCatalogue ne roster cap redL redR))

    0 nativeUnique : UniqueRawNameInsertions name key world error value ne ke (reducedTrace redR)
    nativeUnique = uniqueInsertionsAfterReduction name key world error value ne ke protocol redR (nativeRightUnique cap)

    0 tagsAtBirth : (event : RegistrationEvent name key world error value) ->
      (present : Elem event (rightChronology (retainedBirthChronologies (orchestrationSlots roster)))) ->
      (child, parent : name) -> (component : Component key value world error) ->
      OInsert child (ChildOf parent) component = OInsert (eventChild event) (ChildOf (eventParent event)) (eventComponent event) ->
      (birth : LocatedGeneratedRegistration child parent component (reducedTrace redR)) ->
      (actual : ParentRegistrationYield protocol ne parent component (registrationBefore birth)) ->
      HasCatalogueTag (yieldTag actual) (bilateralReductionBirthEntries (orchestrationSlots roster) cap redL redR event present)
    tagsAtBirth event present child parent component labels birth actual =
      case reductionBirthTagReadback (rightChronologyScan (retainedBirthChronologies (orchestrationSlots roster))) redR event present of
        (observed ** tagReadback) => case o20ChronologyRightCovered (chronologyPairing (retainedBirthChronologies (orchestrationSlots roster))) event present of
          (mirror ** (there, paired)) => snd (bilateralBirthTagReadback (orchestrationSlots roster) cap redL redR mirror event there present paired (yieldTag actual))
            (replace {p = \tag => Elem tag (bilateralTagWord (orchestrationSlots roster) cap redL redR mirror event there present)}
              (trans tagReadback (sym (sameTag observed))) (There (There (There Here))))
      where
        0 sameTag : (observed : LocatedGeneratedRegistration (eventChild event) (eventParent event) (eventComponent event) (reducedTrace redR)) ->
          yieldTag actual = yieldTag (fst (l3r9LocatedBirthDiscipline protocol ne observed (replayDiscipline (chainReplayCapital (reducedPremises redR)))))
        sameTag observed = verify (eventParent event) (registrationBefore observed) (childLabelParent labels) (nativeBirthCutUnique nativeUnique
          (replace {p = \n => LocatedGeneratedRegistration n parent component (reducedTrace redR)} (cong actionOwner labels) birth) observed)
          (fst (l3r9LocatedBirthDiscipline protocol ne observed (replayDiscipline (chainReplayCapital (reducedPremises redR)))))
          where
            0 verify : (p : name) -> (cut : SystemState name key value world error) -> parent = p -> registrationBefore birth = cut ->
              (seen : ParentRegistrationYield protocol ne p (eventComponent event) cut) -> yieldTag actual = yieldTag seen
            verify _ _ Refl Refl seen = nativeYieldTagUnique actual seen

    0 allow : (i : Nat) -> Elem i ids -> (child, parent : name) -> (component : Component key value world error) ->
      (shape : slotLabel first rest i = OInsert child (ChildOf parent) component) ->
      (birth : LocatedGeneratedRegistration child parent component (reducedTrace redR)) ->
      (actual : ParentRegistrationYield protocol ne parent component (registrationBefore birth)) ->
      Elem (yieldTag actual) (map catalogTag (replace {p = ActionCatalogEntries protocol} shape (permits i)))
    allow i inWord child parent component shape birth actual = case bilateralChildSlotCell ne roster cap redL redR first rest exact i
        (snd (reordersSameVertices reordered i) inWord) shape of
      (event ** present ** cell) => finish event present (trans (sym (packCast shape (permits i))) cell)
      where
        0 finish : (event : RegistrationEvent name key world error value) ->
          (present : Elem event (rightChronology (retainedBirthChronologies (orchestrationSlots roster)))) ->
          the (PackedCatalogueCell name protocol) (OInsert child (ChildOf parent) component ** replace {p = ActionCatalogEntries protocol} shape (permits i)) =
            (OInsert (eventChild event) (ChildOf (eventParent event)) (eventComponent event) **
              bilateralReductionBirthEntries (orchestrationSlots roster) cap redL redR event present) ->
          Elem (yieldTag actual) (map catalogTag (replace {p = ActionCatalogEntries protocol} shape (permits i)))
        finish event present cell = replace {p = Elem (yieldTag actual)} (sym (cong childCellTags cell))
          (tagsAtBirth event present child parent component (cong DPair.fst cell) birth actual)

private
0 cellSorted : {name, key, world, error : Type} -> {value : key -> Type} -> {protocol : RegistrationProtocol key value world error} ->
  PackedCatalogueCell name protocol -> Type
cellSorted {protocol} (action ** entries) = ActionCatalogueSorted protocol action entries

export
0 bilateralDecodedCatalogueSorted : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (redL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (redR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) ->
  (exact : commonGuardSlots ne roster = first :: rest) -> (ids : List Nat) -> Reorders (numberSlots 0 (length (first :: rest))) ids ->
  WordCatalogueSorted protocol (map (slotLabel first rest) ids) (readWordCatalog {protocol} (slotLabel first rest) (catalogueAtID protocol first rest
    (replace {p = \slots => WordCatalogEntries protocol (map slotAction slots)} exact (bilateralReductionCatalogue ne roster cap redL redR))) ids)
bilateralDecodedCatalogueSorted {name} {key} {world} {error} {value} ne {ke} {protocol} roster cap redL redR first rest exact ids reordered =
  walk ids (\i => snd (reordersSameVertices reordered i))
  where
    0 permits : (i : Nat) -> ActionCatalogEntries protocol (slotLabel first rest i)
    permits = catalogueAtID protocol first rest (replace {p = \slots => WordCatalogEntries protocol (map slotAction slots)} exact
      (bilateralReductionCatalogue ne roster cap redL redR))

    0 sortAt : (i : Nat) -> Elem i (numberSlots 0 (length (first :: rest))) ->
      (action : Action name key value world error) -> slotLabel first rest i = action ->
      ActionCatalogueSorted protocol (slotLabel first rest i) (permits i)
    sortAt i inR (OInsert child (ChildOf parent) component) shape = case bilateralChildSlotCell ne roster cap redL redR first rest exact i inR shape of
      (event ** present ** cell) => replace {p = cellSorted {protocol}} (sym cell)
        (bilateralBirthEntriesSorted (orchestrationSlots roster) cap redL redR event present)
    sortAt i inR (OInsert child Root component) shape = rewrite shape in ()
    sortAt i inR (ORetire _) shape = rewrite shape in ()
    sortAt i inR (ORemove _) shape = rewrite shape in ()
    sortAt i inR (LBegin _) shape = rewrite shape in ()
    sortAt i inR (LAdvance _) shape = rewrite shape in ()
    sortAt i inR (LDivert _) shape = rewrite shape in ()
    sortAt i inR (LLeave _) shape = rewrite shape in ()
    sortAt i inR (LUnload _) shape = rewrite shape in ()

    0 walk : (word : List Nat) -> ((i : Nat) -> Elem i word -> Elem i (numberSlots 0 (length (first :: rest)))) ->
      WordCatalogueSorted protocol (map (slotLabel first rest) word) (readWordCatalog {protocol} (slotLabel first rest) permits word)
    walk [] within = ()
    walk (i :: more) within = (sortAt i (within i Here) (slotLabel first rest i) Refl,
      walk more (\j, at => within j (There at)))

export
0 rosterChildRole : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) -> {row : GuardSlot name key world error value} ->
  Elem row (commonGuardSlots ne roster) -> {child, parent : name} -> {component : Component key value world error} ->
  slotAction row = OInsert child (ChildOf parent) component -> (site : Nat ** slotRole row = RegistrationSlot parent site)
rosterChildRole ne {right} roster {row} member shape = onlyRegistrationRole ne right
  (replace {p = NativeRosterShape (rootProjection ne right) (slotRole row)} shape (nativeRosterShape ne roster member))

export
0 bilateralBirthMemberCell : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (redL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (redR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  {row : GuardSlot name key world error value} -> (member : Elem row (commonGuardSlots ne roster)) ->
  (parent : name) -> (position : Nat) -> slotRole row = RegistrationSlot parent position ->
  (event : RegistrationEvent name key world error value ** at : Elem event (rightChronology (retainedBirthChronologies (orchestrationSlots roster))) **
    the (PackedCatalogueCell name protocol) (slotAction row ** catalogueAtMember {protocol} (commonGuardSlots ne roster)
      (bilateralReductionCatalogue ne roster cap redL redR) member) =
    (OInsert (eventChild event) (ChildOf (eventParent event)) (eventComponent event) **
      bilateralReductionBirthEntries (orchestrationSlots roster) cap redL redR event at))
bilateralBirthMemberCell {name} {key} {world} {error} {value} ne {protocol} roster cap redL redR {row} member parent position role =
  case commonGuardBirthPermitReadback ne roster permits member parent position role of
    (event ** at ** label ** reads) => (event ** at ** trans
      (cong (\table => (slotAction row ** catalogueAtMember {protocol} (commonGuardSlots ne roster) table member))
        (bilateralCatalogueDefinition ne roster cap redL redR))
      (trans (cong (\c => (slotAction row ** c)) reads) (sym (packCast (sym label) (permits event at)))))
  where
    0 permits : (event : RegistrationEvent name key world error value) -> Elem event (rightChronology (retainedBirthChronologies (orchestrationSlots roster))) ->
      List (CatalogEntry protocol (eventComponent event))
    permits = bilateralReductionBirthEntries (orchestrationSlots roster) cap redL redR
