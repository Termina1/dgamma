module DGamma.CP5CanonicalDecodedChronology

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalInputRoster

import DGamma.CP5CanonicalInterleavingDecode
import DGamma.CP5CanonicalOccurrencePositions
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalPhysicalClasses
import DGamma.CP5CanonicalReducedOrder
import DGamma.CP5CanonicalReducedRoster
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalScopeOrder
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5UniqueRawNameDeletion
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

private
0 readNameMatch : {name : Type} -> (ne : DecEq name) -> (x, y : name) -> sameName ne x y = True -> x = y
readNameMatch ne x y exact with (decEq @{ne} x y)
  readNameMatch ne x y exact | Yes same = same
  readNameMatch ne x y Refl | No _ impossible

private
0 scopeShape : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (earlier, later : Action name key value world error) -> birthScope ne earlier later = True ->
  (actor : name ** parent : Parent name ** component : Component key value world error **
    (earlier = OInsert actor parent component, RequiresResident actor later))
scopeShape {key} {world} {error} {value} ne (OInsert actor parent component) (OInsert child Root other) Refl impossible
scopeShape {key} {world} {error} {value} ne (OInsert actor parent component) (OInsert child (ChildOf required) other) yes =
  (actor ** parent ** component ** (Refl, replace {p = \n => RequiresResident {key} {world} {error} {value} n (OInsert child (ChildOf required) other)}
    (sym (readNameMatch ne actor required yes)) NeedsParent))
scopeShape {key} {world} {error} {value} ne (OInsert actor parent component) (ORetire other) yes =
  (actor ** parent ** component ** (Refl, replace {p = \n => RequiresResident {key} {world} {error} {value} n (ORetire other)}
    (sym (readNameMatch ne actor other yes)) NeedsRetireTarget))
scopeShape {key} {world} {error} {value} ne (OInsert actor parent component) (ORemove other) yes =
  (actor ** parent ** component ** (Refl, replace {p = \n => RequiresResident {key} {world} {error} {value} n (ORemove other)}
    (sym (readNameMatch ne actor other yes)) NeedsRemoveTarget))
scopeShape {key} {world} {error} {value} ne (OInsert actor parent component) (LBegin other) yes =
  (actor ** parent ** component ** (Refl, replace {p = \n => RequiresResident {key} {world} {error} {value} n (LBegin other)}
    (sym (readNameMatch ne actor other yes)) NeedsBeginTarget))
scopeShape {key} {world} {error} {value} ne (OInsert actor parent component) (LAdvance other) yes =
  (actor ** parent ** component ** (Refl, replace {p = \n => RequiresResident {key} {world} {error} {value} n (LAdvance other)}
    (sym (readNameMatch ne actor other yes)) NeedsAdvanceTarget))
scopeShape {key} {world} {error} {value} ne (OInsert actor parent component) (LDivert other) yes =
  (actor ** parent ** component ** (Refl, replace {p = \n => RequiresResident {key} {world} {error} {value} n (LDivert other)}
    (sym (readNameMatch ne actor other yes)) NeedsDivertTarget))
scopeShape {key} {world} {error} {value} ne (OInsert actor parent component) (LLeave other) yes =
  (actor ** parent ** component ** (Refl, replace {p = \n => RequiresResident {key} {world} {error} {value} n (LLeave other)}
    (sym (readNameMatch ne actor other yes)) NeedsLeaveTarget))
scopeShape {key} {world} {error} {value} ne (OInsert actor parent component) (LUnload other) yes =
  (actor ** parent ** component ** (Refl, replace {p = \n => RequiresResident {key} {world} {error} {value} n (LUnload other)}
    (sym (readNameMatch ne actor other yes)) NeedsUnloadTarget))
scopeShape ne (ORetire _) later Refl impossible
scopeShape ne (ORemove _) later Refl impossible
scopeShape ne (LBegin _) later Refl impossible
scopeShape ne (LAdvance _) later Refl impossible
scopeShape ne (LDivert _) later Refl impossible
scopeShape ne (LLeave _) later Refl impossible
scopeShape ne (LUnload _) later Refl impossible

private
0 ordinalCast : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, end : SystemState name key value world error} -> {trace : Transitions initial end} ->
  {a, b : Action name key value world error} -> (same : a = b) -> (hit : LocatedActionOccurrence a trace) ->
  locatedActionOrdinal (replace {p = \action => LocatedActionOccurrence action trace} same hit) = locatedActionOrdinal hit
ordinalCast Refl hit = Refl

private
0 originOrdinalCast : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, end, reached : SystemState name key value world error} ->
  {source : Transitions initial end} -> {target : Transitions initial reached} ->
  (origin : ActionRegistrationReplayCorrespondence name key world error value source target) ->
  {a, b : Action name key value world error} -> (same : a = b) -> (hit : LocatedActionOccurrence a target) ->
  locatedActionOrdinal (replayActionOrigin origin (replace {p = \action => LocatedActionOccurrence action target} same hit)) =
  locatedActionOrdinal (replayActionOrigin origin hit)
originOrdinalCast origin Refl hit = Refl

private
0 reducedBirthSlotOrdinal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} ->
  {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) -> NativeEpisodeInputs protocol inputs ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke right) ->
  {slot : GuardSlot name key world error value} -> Elem slot (commonGuardSlots ne roster) ->
  (parent : name) -> (site : Nat) -> slotRole slot = RegistrationSlot parent site ->
  (hit : LocatedActionOccurrence (slotAction slot) (reducedTrace reduction)) ->
  locatedActionOrdinal (replayActionOrigin (reductionOccurrenceCorrespondence reduction) hit) = site
reducedBirthSlotOrdinal ne roster capital reduction {slot} member parent site role hit =
  case commonGuardBirthEvent ne roster member parent site role of
    (event ** (appears, _, location, label)) => case rightGuardBirthAt (orchestrationSlots roster) event appears of
      (_ ** (_, retained, _)) => case retainedAtNativeBirth retained of
        (sourceBirth ** sourceStamped) => trans (sym (originOrdinalCast (reductionOccurrenceCorrespondence reduction) label hit))
          (trans (uniqueInsertionPosition (nativeRightUnique capital) (eventChild event) (ChildOf (eventParent event)) (ChildOf (eventParent event))
            (eventComponent event) (eventComponent event)
            (replayActionOrigin (reductionOccurrenceCorrespondence reduction)
              (replace {p = \action => LocatedActionOccurrence action (reducedTrace reduction)} label hit))
            (generatedRegistrationActionOccurrence sourceBirth))
            (trans (cong generationBirthOrdinal sourceStamped) location))

private
0 boolNo : (flag : Bool) -> Not (flag = True) -> flag = False
boolNo False _ = Refl
boolNo True refute = void (refute Refl)

private
0 andFirst : (a, b : Bool) -> a && b = True -> a = True
andFirst False b Refl impossible
andFirst True b _ = Refl

private
0 andSecond : (a, b : Bool) -> a && b = True -> b = True
andSecond False b Refl impossible
andSecond True b same = same

private
0 classifyRootSlot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (slot : GuardSlot name key world error value) -> chainRole RootChain (slotRole slot) = True -> classifySlot slot = rootClass
classifyRootSlot (MkGuardSlot RootInputSlot rank action) _ = Refl
classifyRootSlot (MkGuardSlot GeneratedControlSlot rank action) Refl impossible
classifyRootSlot (MkGuardSlot (ActivationSlot _) rank action) Refl impossible
classifyRootSlot (MkGuardSlot (RegistrationSlot _ _) rank action) Refl impossible

private
0 classifyActivationSlot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (slot : GuardSlot name key world error value) -> (position : Nat) -> slotRole slot = ActivationSlot position ->
  classifySlot slot = activationClass (actionOwner (slotAction slot))
classifyActivationSlot (MkGuardSlot (ActivationSlot p) rank action) _ _ = Refl
classifyActivationSlot (MkGuardSlot RootInputSlot rank action) _ Refl impossible
classifyActivationSlot (MkGuardSlot GeneratedControlSlot rank action) _ Refl impossible
classifyActivationSlot (MkGuardSlot (RegistrationSlot _ _) rank action) _ Refl impossible

||| The complete source decoding respects every static edge of the common
||| verifier. Root and own iterator chains are preserved ID projections;
||| scope is forced by native applicability; same-parent births follow the
||| exact ordinal embedding of Lemma-72 deletion.
export
0 rightDecodedGuardChronology : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} ->
  {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) -> NativeEpisodeInputs protocol inputs ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) ->
  commonGuardSlots ne roster = first :: rest ->
  (ids : List Nat) -> Reorders (numberSlots 0 (length (first :: rest))) ids ->
  CanonicalWord ne ke (map (slotLabel first rest) ids) (reducedTrace reduction) ->
  ((query : DecodeClass name) -> classWord (classEquality @{ne}) (fst . classedID first rest) query (numberSlots 0 (length (first :: rest))) =
    classWord (classEquality @{ne}) (fst . classedID first rest) query ids) -> Chronology (guardRosterEdge ne (first :: rest)) ids
rightDecodedGuardChronology {name} {key} {world} {error} {value} ne ke protocol {right} roster capital reduction
    first rest alphabet ids permutation word preserves = chronologyByPositions (guardRosterEdge ne (first :: rest)) ids reject
  where
    0 reducedUnique : UniqueRawNameInsertions name key world error value ne ke (reducedTrace reduction)
    reducedUnique = uniqueInsertionsAfterReduction name key world error value ne ke protocol reduction (nativeRightUnique capital)

    0 queryTest : DecodeClass name -> Nat -> Bool
    queryTest group = classMember (classEquality @{ne}) (fst . classedID first rest) group

    0 beforeInsideClass : (query : DecodeClass name) -> {from, to : Nat} ->
      (atFrom : Elem from ids) -> (atTo : Elem to ids) ->
      fst (classedID first rest from) = query -> fst (classedID first rest to) = query ->
      LTE (memberIndex atTo) (memberIndex atFrom) -> Not (LT from to)
    beforeInsideClass query {from} {to} atFrom atTo exactFrom exactTo =
      increasingClassRejectsLate (queryTest query) ids
        (replace {p = ByOrdinal id 0} (preserves query)
          (increasingFilteredIDs (queryTest query) (numberSlots 0 (length (first :: rest))) (allSlotIDsIncrease 0 (length (first :: rest)))))
        atFrom atTo (classIncluded ne (fst . classedID first rest) query from exactFrom) (classIncluded ne (fst . classedID first rest) query to exactTo)

    0 slotHit : (i : Nat) -> (slot : GuardSlot name key world error value) -> slotAt (first :: rest) i = Just slot ->
      (member : Elem i ids) ->
      (hit : LocatedActionOccurrence (slotAction slot) (reducedTrace reduction) ** locatedActionOrdinal hit = memberIndex member)
    slotHit i slot found member = case locateDecodedID (slotLabel first rest) ids word i member of
      (hit ** at) => (replace {p = \action => LocatedActionOccurrence action (reducedTrace reduction)} (slotLabelPresent first rest i slot found) hit **
        trans (ordinalCast (slotLabelPresent first rest i slot found) hit) at)

    0 reject : (from, to : Nat) -> (atFrom : Elem from ids) -> (atTo : Elem to ids) ->
      LTE (memberIndex atTo) (memberIndex atFrom) -> guardRosterEdge ne (first :: rest) from to = False
    reject from to atFrom atTo tooLate = case readNumberedSlot (first :: rest) from (snd (reordersSameVertices permutation from) atFrom) of
      (former ** (listedFrom, foundFrom)) => case readNumberedSlot (first :: rest) to (snd (reordersSameVertices permutation to) atTo) of
        (latter ** (listedTo, foundTo)) => checked former latter listedFrom listedTo foundFrom foundTo
      where
        0 checked : (fromSlot, toSlot : GuardSlot name key world error value) ->
          Elem fromSlot (first :: rest) -> Elem toSlot (first :: rest) ->
          slotAt (first :: rest) from = Just fromSlot -> slotAt (first :: rest) to = Just toSlot ->
          guardRosterEdge ne (first :: rest) from to = False
        checked fromSlot toSlot listedFrom listedTo exactFrom exactTo =
          rewrite exactFrom in rewrite exactTo in
          rewrite boolNo (lt from to && chainRole RootChain (slotRole fromSlot) && chainRole RootChain (slotRole toSlot)) noRoot in
          rewrite boolNo (birthScope ne (slotAction fromSlot) (slotAction toSlot)) noScope in
          boolNo (slotLocalPrecedence ne from to fromSlot toSlot (slotRole fromSlot) (slotRole toSlot))
            (noSlotOrder (slotRole fromSlot) (slotRole toSlot) Refl Refl)
          where
            0 inWordOrder : {leftAction, rightAction : Action name key value world error} ->
              (fromHit : LocatedActionOccurrence leftAction (reducedTrace reduction)) -> (toHit : LocatedActionOccurrence rightAction (reducedTrace reduction)) ->
              locatedActionOrdinal fromHit = memberIndex atFrom -> locatedActionOrdinal toHit = memberIndex atTo ->
              Not (LT (locatedActionOrdinal fromHit) (locatedActionOrdinal toHit))
            inWordOrder fromHit toHit fromSite toSite earlier = succNotLTEpred (transitive
              (replace {p = LT (memberIndex atFrom)} toSite (replace {p = \n => LT n (locatedActionOrdinal toHit)} fromSite earlier)) tooLate)

            0 noRoot : Not (lt from to && chainRole RootChain (slotRole fromSlot) && chainRole RootChain (slotRole toSlot) = True)
            noRoot yes = beforeInsideClass rootClass atFrom atTo
              (trans (cong fst (classedIDPresent first rest from fromSlot exactFrom))
                (classifyRootSlot fromSlot (andFirst (chainRole RootChain (slotRole fromSlot)) (chainRole RootChain (slotRole toSlot))
                  (andSecond (lt from to) _ yes))))
              (trans (cong fst (classedIDPresent first rest to toSlot exactTo))
                (classifyRootSlot toSlot (andSecond (chainRole RootChain (slotRole fromSlot)) (chainRole RootChain (slotRole toSlot))
                  (andSecond (lt from to) _ yes)))) tooLate
              (ltReflectsLT from to (andFirst (lt from to) _ yes))

            0 noScope : Not (birthScope ne (slotAction fromSlot) (slotAction toSlot) = True)
            noScope yes = case scopeShape ne (slotAction fromSlot) (slotAction toSlot) yes of
              (actor ** parent ** component ** (birthLabel, needs)) => case slotHit from fromSlot exactFrom atFrom of
                (fromHit ** fromSite) => case slotHit to toSlot exactTo atTo of
                  (toHit ** toSite) => inWordOrder fromHit toHit fromSite toSite
                    (replace {p = \n => LT n (locatedActionOrdinal toHit)} (ordinalCast birthLabel fromHit)
                      (nativeScopeOrdinals ne ke (reducedTrace reduction) (wordAligned word)
                        (replayInitialEmpty (nativeRightReplay capital)) reducedUnique actor
                        (replace {p = \action => LocatedActionOccurrence action (reducedTrace reduction)} birthLabel fromHit) toHit needs))

            0 noSlotOrder : (fromRole, toRole : SlotRole name) -> slotRole fromSlot = fromRole -> slotRole toSlot = toRole ->
              Not (slotLocalPrecedence ne from to fromSlot toSlot fromRole toRole = True)
            noSlotOrder (ActivationSlot i) (ActivationSlot j) leftRole rightRole yes =
              beforeInsideClass (activationClass (actionOwner (slotAction fromSlot))) atFrom atTo
                (trans (cong fst (classedIDPresent first rest from fromSlot exactFrom)) (classifyActivationSlot fromSlot i leftRole))
                (trans (cong fst (classedIDPresent first rest to toSlot exactTo)) (trans (classifyActivationSlot toSlot j rightRole)
                  (cong activationClass (sym (readNameMatch ne (actionOwner (slotAction fromSlot)) (actionOwner (slotAction toSlot))
                    (andFirst (sameName ne (actionOwner (slotAction fromSlot)) (actionOwner (slotAction toSlot))) (lt from to) yes)))))) tooLate
                (ltReflectsLT from to (andSecond (sameName ne (actionOwner (slotAction fromSlot)) (actionOwner (slotAction toSlot))) (lt from to) yes))
            noSlotOrder (RegistrationSlot p i) (RegistrationSlot q j) leftRole rightRole yes =
              case slotHit from fromSlot exactFrom atFrom of
                (fromHit ** fromSite) => case slotHit to toSlot exactTo atTo of
                  (toHit ** toSite) => inWordOrder fromHit toHit fromSite toSite
                    (reductionReflectsSourceOrder ne ke protocol (reductionDeletionDerivation reduction) fromHit toHit
                      (replace {p = LT (locatedActionOrdinal (replayActionOrigin (reductionOccurrenceCorrespondence reduction) fromHit))}
                        (sym (reducedBirthSlotOrdinal ne roster capital reduction (replace {p = Elem toSlot} (sym alphabet) listedTo) q j rightRole toHit))
                        (replace {p = \n => LT n j}
                          (sym (reducedBirthSlotOrdinal ne roster capital reduction (replace {p = Elem fromSlot} (sym alphabet) listedFrom) p i leftRole fromHit))
                          (ltReflectsLT i j (andSecond (sameName ne p q) (lt i j) yes)))))
            noSlotOrder RootInputSlot RootInputSlot _ _ Refl impossible
            noSlotOrder RootInputSlot GeneratedControlSlot _ _ Refl impossible
            noSlotOrder RootInputSlot (ActivationSlot _) _ _ Refl impossible
            noSlotOrder RootInputSlot (RegistrationSlot _ _) _ _ Refl impossible
            noSlotOrder GeneratedControlSlot RootInputSlot _ _ Refl impossible
            noSlotOrder GeneratedControlSlot GeneratedControlSlot _ _ Refl impossible
            noSlotOrder GeneratedControlSlot (ActivationSlot _) _ _ Refl impossible
            noSlotOrder GeneratedControlSlot (RegistrationSlot _ _) _ _ Refl impossible
            noSlotOrder (ActivationSlot _) RootInputSlot _ _ Refl impossible
            noSlotOrder (ActivationSlot _) GeneratedControlSlot _ _ Refl impossible
            noSlotOrder (ActivationSlot _) (RegistrationSlot _ _) _ _ Refl impossible
            noSlotOrder (RegistrationSlot _ _) RootInputSlot _ _ Refl impossible
            noSlotOrder (RegistrationSlot _ _) GeneratedControlSlot _ _ Refl impossible
            noSlotOrder (RegistrationSlot _ _) (ActivationSlot _) _ _ Refl impossible
