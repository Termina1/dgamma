module DGamma.CP5CanonicalTransientBirthOrder

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4SupportQuiescence
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalLeafProtocol
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5ConfluenceSortPlacement
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5L3R13ControlHead
import DGamma.CP5L3R13ControlRoster
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

%unbound_implicits on

public export
birthDeclaration : (keyEq : DecEq key) -> (shared : key) ->
  Action name key value world error -> Bool
birthDeclaration keyEq shared (OInsert _ _ component) =
  elemDec @{keyEq} shared (dependencies (componentProvisions component))
birthDeclaration _ _ _ = False

public export
keyedLabel : (keyEq : DecEq key) -> (shared : key) ->
  (name -> Parent name -> List label) -> Action name key value world error -> List label
keyedLabel keyEq shared classify action@(OInsert actor parent _) =
  if birthDeclaration keyEq shared action then classify actor parent else []
keyedLabel _ _ _ _ = []

private
0 memberOfDeclaration : (keyEq : DecEq key) -> (shared : key) -> (items : List key) ->
  elemDec @{keyEq} shared items = True -> Elem shared items
memberOfDeclaration keyEq shared [] Refl impossible
memberOfDeclaration keyEq shared (item :: items) seen with (decEq @{keyEq} shared item)
  memberOfDeclaration keyEq shared (shared :: items) seen | Yes Refl = Here
  memberOfDeclaration keyEq shared (item :: items) seen | No _ =
    There (memberOfDeclaration keyEq shared items seen)

private
0 keyedLabelView : (keyEq : DecEq key) -> (shared : key) ->
  (classify : name -> Parent name -> List label) -> (action : Action name key value world error) ->
  Either (keyedLabel keyEq shared classify action = [])
    (born : name ** parent : Parent name ** component : Component key value world error **
      (action = OInsert born parent component, Elem shared (dependencies (componentProvisions component))))
keyedLabelView keyEq shared classify (OInsert born parent component)
  with (elemDec @{keyEq} shared (dependencies (componentProvisions component))) proof declared
  keyedLabelView keyEq shared classify (OInsert born parent component) | False = Left Refl
  keyedLabelView keyEq shared classify (OInsert born parent component) | True =
    Right (born ** parent ** component ** (Refl, memberOfDeclaration keyEq shared _ declared))
keyedLabelView _ _ _ (ORetire _) = Left Refl
keyedLabelView _ _ _ (ORemove _) = Left Refl
keyedLabelView _ _ _ (LBegin _) = Left Refl
keyedLabelView _ _ _ (LAdvance _) = Left Refl
keyedLabelView _ _ _ (LDivert _) = Left Refl
keyedLabelView _ _ _ (LLeave _) = Left Refl
keyedLabelView _ _ _ (LUnload _) = Left Refl

private
0 keyedLabelsCommute : (nameEq : DecEq name) -> (keyEq : DecEq key) -> (shared : key) ->
  (classify : name -> Parent name -> List label) ->
  (left, right : Action name key value world error) ->
  (before, cut, last : SystemState name key value world error) ->
  (leftTag, rightTag : RuleTag) ->
  applyAction @{nameEq} @{keyEq} left before = Just (leftTag, cut) ->
  applyAction @{nameEq} @{keyEq} right cut = Just (rightTag, last) ->
  keyedLabel keyEq shared classify left ++ keyedLabel keyEq shared classify right =
    keyedLabel keyEq shared classify right ++ keyedLabel keyEq shared classify left
keyedLabelsCommute nameEq keyEq shared classify left right before cut last leftTag rightTag leftRaw rightRaw =
  case keyedLabelView keyEq shared classify left of
    Left empty => rewrite empty in sym (appendNilRightNeutral (keyedLabel keyEq shared classify right))
    Right (l ** lp ** lc ** (leftExact, lm)) => case keyedLabelView keyEq shared classify right of
      Left empty => rewrite empty in appendNilRightNeutral (keyedLabel keyEq shared classify left)
      Right (r ** rp ** rc ** (rightExact, rm)) =>
        void (sortAdjacentBirthsDisjoint nameEq keyEq shared l r lp rp lc rc lm rm before cut last leftTag rightTag
          (replace {p = \a => applyAction @{nameEq} @{keyEq} a before = Just (leftTag, cut)} leftExact leftRaw)
          (replace {p = \a => applyAction @{nameEq} @{keyEq} a cut = Just (rightTag, last)} rightExact rightRaw))

%unbound_implicits off

public export
0 keyedLabelWord :
  {name, key, world, error, label : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (shared : key) ->
  (classify : name -> Parent name -> List label) ->
  {first, last : SystemState name key value world error} ->
  Transitions first last -> List label
keyedLabelWord {name} {key} {world} {error} {value} keyEq shared classify =
  traceActionFold name key world error value (List label)
    (\action, later => keyedLabel keyEq shared classify action ++ later) []

export
0 keyedLabelAppend :
  {name, key, world, error, label : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (shared : key) ->
  (classify : name -> Parent name -> List label) ->
  {first, cut, last : SystemState name key value world error} ->
  (prior : Transitions first cut) -> (suffix : Transitions cut last) ->
  keyedLabelWord keyEq shared classify (appendTransitions prior suffix) =
    keyedLabelWord keyEq shared classify prior ++ keyedLabelWord keyEq shared classify suffix
keyedLabelAppend keyEq shared classify NoTransitions suffix = Refl
keyedLabelAppend keyEq shared classify (MoreTransitions step rest) suffix =
  trans (cong (keyedLabel keyEq shared classify (transitionAction step) ++) (keyedLabelAppend keyEq shared classify rest suffix))
    (appendAssociative (keyedLabel keyEq shared classify (transitionAction step))
      (keyedLabelWord keyEq shared classify rest) (keyedLabelWord keyEq shared classify suffix))

private
0 keyedLabelPair :
  {name, key, world, error, label : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (shared : key) ->
  (classify : name -> Parent name -> List label) ->
  {first, cut, last : SystemState name key value world error} ->
  (left : Transition first cut) -> (right : Transition cut last) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions left (MoreTransitions right NoTransitions)) ->
  keyedLabel keyEq shared classify (transitionAction left) ++ keyedLabel keyEq shared classify (transitionAction right) =
    keyedLabel keyEq shared classify (transitionAction right) ++ keyedLabel keyEq shared classify (transitionAction left)
keyedLabelPair nameEq keyEq shared classify {first} {cut} {last} _ _
  (AlignedStep left leftTag leftRun _ (AlignedStep right rightTag rightRun _ AlignedEnd)) =
    keyedLabelsCommute nameEq keyEq shared classify left right first cut last leftTag rightTag
      (checkedActionProjects nameEq keyEq left first cut leftTag leftRun)
      (checkedActionProjects nameEq keyEq right cut last rightTag rightRun)

private
0 keyedLabelDiamond :
  {name, key, world, error, label : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (shared : key) ->
  (classify : name -> Parent name -> List label) ->
  {first, cut, last : SystemState name key value world error} ->
  (left : Transition first cut) -> (right : Transition cut last) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (later : List label) ->
  keyedLabel keyEq shared classify (transitionAction left) ++ (keyedLabel keyEq shared classify (transitionAction right) ++ later) =
  keyedLabel keyEq shared classify (transitionAction (movedRight diamond)) ++
    (keyedLabel keyEq shared classify (transitionAction (movedLeft diamond)) ++ later)
keyedLabelDiamond nameEq keyEq shared classify left right diamond later =
  rewrite sym (movedLeftAction diamond) in rewrite sym (movedRightAction diamond) in
    trans (appendAssociative
      (keyedLabel keyEq shared classify (transitionAction (movedLeft diamond)))
      (keyedLabel keyEq shared classify (transitionAction (movedRight diamond))) later)
      (trans (cong (++ later) (sym (keyedLabelPair nameEq keyEq shared classify
        (movedRight diamond) (movedLeft diamond) (movedPairAligned diamond))))
        (sym (appendAssociative (keyedLabel keyEq shared classify (transitionAction (movedRight diamond)))
          (keyedLabel keyEq shared classify (transitionAction (movedLeft diamond))) later)))

private
0 keyedLabelSwap :
  {name, key, world, error, label : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (shared : key) ->
  (classify : name -> Parent name -> List label) ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, first, cut, last, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) -> (prior : Transitions initial first) ->
  (left : Transition first cut) -> (right : Transition cut last) ->
  (suffix : Transitions last originalFinal) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (result : AdjacentSwapResult name key world error value protocol nameEq keyEq original prior left right suffix diamond) ->
  keyedLabelWord keyEq shared classify original = keyedLabelWord keyEq shared classify (swappedTrace result)
keyedLabelSwap {name} {key} {world} {error} {value} nameEq keyEq shared classify original prior left right suffix diamond result =
  trans (cong (keyedLabelWord keyEq shared classify) (sym (originalDecomposition result)))
    (trans (keyedLabelAppend keyEq shared classify prior (MoreTransitions left (MoreTransitions right suffix)))
      (trans (cong (keyedLabelWord keyEq shared classify prior ++) bodies)
        (trans (sym (keyedLabelAppend keyEq shared classify prior (MoreTransitions (movedRight diamond)
          (MoreTransitions (movedLeft diamond) (replayedSuffix result)))))
          (cong (keyedLabelWord keyEq shared classify) (sym (swappedDecomposition result))))))
  where
    0 tails : keyedLabelWord keyEq shared classify suffix = keyedLabelWord keyEq shared classify (replayedSuffix result)
    tails = sym (sealedSuffixActionFoldSame name key world error value nameEq keyEq (List label)
      (\action, later => keyedLabel keyEq shared classify action ++ later) [] (sealedSuffixReplay result))

    0 bodies : keyedLabelWord keyEq shared classify (MoreTransitions left (MoreTransitions right suffix)) =
      keyedLabelWord keyEq shared classify (MoreTransitions (movedRight diamond)
        (MoreTransitions (movedLeft diamond) (replayedSuffix result)))
    bodies = trans (cong (\later => keyedLabel keyEq shared classify (transitionAction left) ++
      (keyedLabel keyEq shared classify (transitionAction right) ++ later)) tails)
      (keyedLabelDiamond nameEq keyEq shared classify left right diamond (keyedLabelWord keyEq shared classify (replayedSuffix result)))

||| All literal adjacent routes preserve the complete historical sequence of
||| claimants of each declared key. They cannot interchange two lifetimes of
||| a key even if those lifetimes are both over in the endpoint support graph.
export
0 keyedLabelInvariant :
  {name, key, world, error, label : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  (shared : key) -> (classify : name -> Parent name -> List label) -> FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq left right ->
  keyedLabelWord keyEq shared classify left = keyedLabelWord keyEq shared classify right
keyedLabelInvariant shared classify FiniteAdjacentSwapDone = Refl
keyedLabelInvariant {nameEq} {keyEq} shared classify
  (FiniteAdjacentSwapStep original prior left right suffix _ diamond result target tail) =
    trans (keyedLabelSwap nameEq keyEq shared classify original prior left right suffix diamond result)
      (keyedLabelInvariant shared classify tail)

||| The physical birth word for one key. This forgets all runtime tables;
||| an inactive or retired binding still reserves its declared provisions.
public export
0 sharedBirthWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (shared : key) ->
  {first, last : SystemState name key value world error} ->
  Transitions first last -> List name
sharedBirthWord {name} {key} {world} {error} {value} keyEq shared =
  keyedLabelWord keyEq shared (\n, _ => [n])

||| All literal adjacent routes preserve the complete historical sequence of
||| claimants of each declared key. They cannot interchange two lifetimes of
||| a key even if those lifetimes are both over in the endpoint support graph.
export
0 sharedBirthOrderInvariant :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  (shared : key) -> FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq left right ->
  sharedBirthWord keyEq shared left = sharedBirthWord keyEq shared right
sharedBirthOrderInvariant shared = keyedLabelInvariant shared (\n, _ => [n])

private
0 noElemEmpty : {a : Type} -> {value : a} -> Not (Elem value [])
noElemEmpty Here impossible
noElemEmpty (There _) impossible

public export
sharedKeySpec : CoeffectSpec Bool
sharedKeySpec = MkCoeffectSpec [False] (UniqueCons noElemEmpty UniqueNil)

public export
parentYield : StepEffect Bool (const Unit) Unit Unit [] emptySpec
parentYield = MkStepEffect (Just 0)
  (\NoDepValues, before => Right (before, id))
  (\NoDepValues, before, after, inverse, outcome, canonical =>
    replace {p = \run => case run of
      Left _ => Unit
      Right (next, undo) => undo (normalizeLocal emptySpec next) = before} outcome canonical)

public export
transientParent : Component Bool (const Unit) Unit Unit
transientParent = MkComponent emptySpec emptySpec [parentYield, parentYield]

public export
reservoir : Component Bool (const Unit) Unit Unit
reservoir = MkComponent emptySpec sharedKeySpec
  [MkStepEffect Nothing (\NoDepValues, _ => Left ()) (\NoDepValues, _, _, _, outcome, _ =>
    case outcome of Refl impossible)]

public export
TransientState : Type
TransientState = SystemState Nat Bool (const Unit) Unit Unit

public export
transientStart : TransientState
transientStart = MkSystemState () emptyContext

public export
transientNames : DecEq Nat
transientNames = %search

public export
transientKeys : DecEq Bool
transientKeys = %search

public export
0 getChecked : {t : Type} -> (result : Maybe t) -> isJust result = True -> t
getChecked (Just value) _ = value
getChecked Nothing Refl impossible

public export
traceWord : (packed : Bool) -> List (Action Nat Bool (const Unit) Unit Unit)
traceWord False =
  [OInsert 0 Root transientParent, LBegin 0,
   OInsert 1 (ChildOf 0) reservoir, LAdvance 0, ORetire 1, ORemove 1,
   OInsert 2 Root reservoir, ORetire 2, ORemove 2,
   OInsert 3 (ChildOf 0) reservoir, LAdvance 0, ORetire 3, ORemove 3]
traceWord True =
  [OInsert 0 Root transientParent, OInsert 2 Root reservoir, ORetire 2, ORemove 2,
   LBegin 0, OInsert 1 (ChildOf 0) reservoir, LAdvance 0, ORetire 1, ORemove 1,
   OInsert 3 (ChildOf 0) reservoir, LAdvance 0, ORetire 3, ORemove 3]

public export
0 transientWordRun : (packed : Bool) -> CanonicalWordRun transientNames transientKeys transientStart (traceWord packed)
transientWordRun False = getChecked (checkCanonicalWord transientNames transientKeys transientStart (traceWord False)) Refl
transientWordRun True = getChecked (checkCanonicalWord transientNames transientKeys transientStart (traceWord True)) Refl

public export
0 transientTape : (packed : Bool) ->
  CertifiedActionTrace Nat Bool Unit Unit (const Unit) transientNames transientKeys transientStart
transientTape packed = wordExecution (transientWordRun packed)

||| Only 0 runs lifecycle steps. The other three names are inert reservations,
||| not competing active providers, and all three are absent at both endpoints.
export
0 transientEndpoints : (packed : Bool) ->
  ( supportSet @{transientNames} @{transientKeys} (certifiedFinal (transientTape packed))
  , quiet @{transientNames} @{transientKeys} (certifiedFinal (transientTape packed))
  , noFailedFibers (certifiedFinal (transientTape packed)) ) = ([0], True, True)
transientEndpoints False = Refl
transientEndpoints True = Refl

||| An availability-respecting, physically packed execution can lie outside
||| the component of a closing-free trace under *any number* of literal local
||| diamonds. The transient root reservation (2) can be placed in front of
||| lifecycle without a guard failure if the entire lifetime is moved at once.
||| No chain of single-step swaps can achieve this: it would reverse births
||| 1 and 2, which claim the same key even though neither reaches the endpoint.
|||
export
0 noAdjacentReplayToPackedTransientTrace :
  (protocol : RegistrationProtocol Bool (const Unit) Unit Unit) ->
  Not (FiniteAdjacentSwapDerivation Nat Bool Unit Unit (const Unit) protocol transientNames transientKeys
    (certifiedTrace (transientTape False)) (certifiedTrace (transientTape True)))
noAdjacentReplayToPackedTransientTrace protocol route =
  case sharedBirthOrderInvariant {nameEq = transientNames} {keyEq = transientKeys} False route of
    Refl impossible

||| True marks an orchestrator birth; False marks a yield of the selected actor.
||| Births of children of other actors are irrelevant to this projection.
public export
birthRole : {name : Type} -> (nameEq : DecEq name) -> (selected : name) -> name -> Parent name -> List Bool
birthRole nameEq selected _ Root = [True]
birthRole nameEq selected _ (ChildOf parent) = case decEq @{nameEq} selected parent of
  Yes _ => [False]
  No _ => []

public export
0 birthRoles : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) -> (shared : key) ->
  Transitions {name} {key} {value} {world} {error} first end -> List Bool
birthRoles nameEq keyEq selected shared = keyedLabelWord keyEq shared (birthRole nameEq selected)

export
0 sourceBirthRoles : birthRoles transientNames transientKeys 0 False (certifiedTrace (transientTape False)) = [False, True, False]
sourceBirthRoles = Refl

public export
transientCatalog : (tag : Nat) -> Maybe (component : Component Bool (const Unit) Unit Unit **
  (dependencies (componentDependencies component) = [], untaggedProgram (componentProgram component) = True))
transientCatalog 0 = Just (reservoir ** (Refl, Refl))
transientCatalog (S _) = Nothing

public export
transientProtocol : RegistrationProtocol Bool (const Unit) Unit Unit
transientProtocol = leafRegistrationProtocol transientCatalog


public export
0 transientWordEvidence : (packed : Bool) -> CanonicalWord transientNames transientKeys (traceWord packed) (certifiedTrace (transientTape packed))
transientWordEvidence packed = wordEvidence (transientWordRun packed)

public export
0 transientCut : Nat -> TransientState
transientCut at = wordSourceAt at (certifiedTrace (transientTape False))

public export
0 transientRootFiber : Bool -> Fiber Nat Bool (const Unit) Unit Unit
transientRootFiber False = MkFiber transientParent Root False emptyOwned
  (Reloading [parentYield, parentYield] id EmptyView)
transientRootFiber True = MkFiber transientParent Root False
  (restrictOwnedPreservingOrder @{transientKeys} emptySpec emptyContext)
  (Reloading [parentYield] (pushLocalUndo @{transientKeys} emptySpec id id) EmptyView)

private
0 readTransientFirstYield : lookupFiber @{transientNames} 0 (registry (transientCut 2)) = Just (transientRootFiber False)
readTransientFirstYield = Refl

private
0 readTransientSecondYield : lookupFiber @{transientNames} 0 (registry (transientCut 9)) = Just (transientRootFiber True)
readTransientSecondYield = Refl

private
0 licenseObservedTransient : (ordinal : Nat) -> Maybe (Action Nat Bool (const Unit) Unit Unit) -> Type
licenseObservedTransient ordinal Nothing = Unit
licenseObservedTransient ordinal (Just action) = RegistrationStepProvenance transientProtocol transientNames action (transientCut ordinal)

private
0 transientLicensesAt : (ordinal : Nat) -> licenseObservedTransient ordinal (wordActionAt ordinal (traceWord False))
transientLicensesAt 0 = (0 ** Refl)
transientLicensesAt 1 = ()
transientLicensesAt 2 = MkParentRegistrationYield (transientRootFiber False) readTransientFirstYield
  parentYield [parentYield] id EmptyView Refl Here 0 1 Refl Refl 0 Refl Refl
transientLicensesAt 3 = ()
transientLicensesAt 4 = ()
transientLicensesAt 5 = ()
transientLicensesAt 6 = (1 ** Refl)
transientLicensesAt 7 = ()
transientLicensesAt 8 = ()
transientLicensesAt 9 = MkParentRegistrationYield (transientRootFiber True) readTransientSecondYield
  parentYield [] (pushLocalUndo @{transientKeys} emptySpec id id) EmptyView Refl Here 0 1 Refl Refl 0 Refl Refl
transientLicensesAt 10 = ()
transientLicensesAt 11 = ()
transientLicensesAt 12 = ()
transientLicensesAt (S (S (S (S (S (S (S (S (S (S (S (S (S _))))))))))))) = ()

private
0 licenseTransientOccurrence : {before, after : TransientState} -> (step : Transition before after) ->
  OccursIn step (certifiedTrace (transientTape False)) ->
  RegistrationStepProvenance transientProtocol transientNames (transitionAction step) before
licenseTransientOccurrence step occurs = case locateWordOccurrence
  {first = transientStart} {end = certifiedFinal (transientTape False)} {tape = certifiedTrace (transientTape False)}
  {word = traceWord False} step occurs (transientWordEvidence False) of
    (ordinal ** (site, cut)) => transfer ordinal site cut
  where
    0 transfer : (ordinal : Nat) -> wordActionAt ordinal (traceWord False) = Just (transitionAction step) ->
      transientCut ordinal = before -> RegistrationStepProvenance transientProtocol transientNames (transitionAction step) before
    transfer ordinal site cut = replace
      {p = RegistrationStepProvenance transientProtocol transientNames (transitionAction step)} cut
      (replace {p = licenseObservedTransient ordinal} site (transientLicensesAt ordinal))

private
0 noTransientRecovery : wordNeverRecovers (transientWordEvidence False) = True
noTransientRecovery = Refl


public export
data TransientAdvanceStamp : Bool -> Nat -> Nat -> Type where
  TransientFirstIter : TransientAdvanceStamp False 0 3
  PackedFirstIter : TransientAdvanceStamp True 0 6
  TransientFinish : {packed : Bool} -> TransientAdvanceStamp packed 0 10

public export
0 transientAdvanceFiber : {packed : Bool} -> {actor, ordinal : Nat} ->
  TransientAdvanceStamp packed actor ordinal -> Fiber Nat Bool (const Unit) Unit Unit
transientAdvanceFiber {ordinal} _ = transientRootFiber (equalNat ordinal 10)

private
0 readTransientAdvance : (packed : Bool) -> {actor, ordinal : Nat} ->
  (stamp : TransientAdvanceStamp packed actor ordinal) ->
  lookupFiber @{transientNames} actor (registry (wordSourceAt ordinal (certifiedTrace (transientTape packed)))) =
    Just (transientAdvanceFiber stamp)
readTransientAdvance False TransientFirstIter = Refl
readTransientAdvance True PackedFirstIter = Refl
readTransientAdvance False TransientFinish = Refl
readTransientAdvance True TransientFinish = Refl

private
advanceOnly : Action Nat Bool (const Unit) Unit Unit -> Maybe Nat
advanceOnly (LAdvance n) = Just n
advanceOnly _ = Nothing

private
0 stampOfAdvance : (packed : Bool) -> (ordinal, actor : Nat) ->
  (wordActionAt ordinal (traceWord packed) >>= advanceOnly) = Just actor -> TransientAdvanceStamp packed actor ordinal
stampOfAdvance False Z _ read = void (nothingIsNotJust read)
stampOfAdvance False (S Z) _ read = void (nothingIsNotJust read)
stampOfAdvance False (S (S Z)) _ read = void (nothingIsNotJust read)
stampOfAdvance False (S (S (S Z))) _ read = replace {p = \n => TransientAdvanceStamp False n 3} (justInjective read) TransientFirstIter
stampOfAdvance False (S (S (S (S Z)))) _ read = void (nothingIsNotJust read)
stampOfAdvance False (S (S (S (S (S Z))))) _ read = void (nothingIsNotJust read)
stampOfAdvance False (S (S (S (S (S (S Z)))))) _ read = void (nothingIsNotJust read)
stampOfAdvance False (S (S (S (S (S (S (S Z))))))) _ read = void (nothingIsNotJust read)
stampOfAdvance False (S (S (S (S (S (S (S (S Z)))))))) _ read = void (nothingIsNotJust read)
stampOfAdvance False (S (S (S (S (S (S (S (S (S Z))))))))) _ read = void (nothingIsNotJust read)
stampOfAdvance False (S (S (S (S (S (S (S (S (S (S Z)))))))))) _ read = replace {p = \n => TransientAdvanceStamp False n 10} (justInjective read) TransientFinish
stampOfAdvance False (S (S (S (S (S (S (S (S (S (S (S Z))))))))))) _ read = void (nothingIsNotJust read)
stampOfAdvance False (S (S (S (S (S (S (S (S (S (S (S (S Z)))))))))))) _ read = void (nothingIsNotJust read)
stampOfAdvance False (S (S (S (S (S (S (S (S (S (S (S (S (S more))))))))))))) _ read = void (nothingIsNotJust read)
stampOfAdvance True Z _ read = void (nothingIsNotJust read)
stampOfAdvance True (S Z) _ read = void (nothingIsNotJust read)
stampOfAdvance True (S (S Z)) _ read = void (nothingIsNotJust read)
stampOfAdvance True (S (S (S Z))) _ read = void (nothingIsNotJust read)
stampOfAdvance True (S (S (S (S Z)))) _ read = void (nothingIsNotJust read)
stampOfAdvance True (S (S (S (S (S Z))))) _ read = void (nothingIsNotJust read)
stampOfAdvance True (S (S (S (S (S (S Z)))))) _ read = replace {p = \n => TransientAdvanceStamp True n 6} (justInjective read) PackedFirstIter
stampOfAdvance True (S (S (S (S (S (S (S Z))))))) _ read = void (nothingIsNotJust read)
stampOfAdvance True (S (S (S (S (S (S (S (S Z)))))))) _ read = void (nothingIsNotJust read)
stampOfAdvance True (S (S (S (S (S (S (S (S (S Z))))))))) _ read = void (nothingIsNotJust read)
stampOfAdvance True (S (S (S (S (S (S (S (S (S (S Z)))))))))) _ read = replace {p = \n => TransientAdvanceStamp True n 10} (justInjective read) TransientFinish
stampOfAdvance True (S (S (S (S (S (S (S (S (S (S (S Z))))))))))) _ read = void (nothingIsNotJust read)
stampOfAdvance True (S (S (S (S (S (S (S (S (S (S (S (S Z)))))))))))) _ read = void (nothingIsNotJust read)
stampOfAdvance True (S (S (S (S (S (S (S (S (S (S (S (S (S more))))))))))))) _ read = void (nothingIsNotJust read)

export
0 inspectTransientAdvance : (packed : Bool) -> (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {before, after : TransientState} -> (actor : Nat) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{ne} @{ke} (LAdvance actor) before = Just (tag, after)) ->
  OccursIn (Fired {before} {afterState = after} ne ke (LAdvance actor) tag checked)
    (certifiedTrace (transientTape packed)) ->
  (ordinal : Nat ** stamp : TransientAdvanceStamp packed actor ordinal **
    lookupFiber @{ne} actor (registry before) = Just (transientAdvanceFiber stamp))
inspectTransientAdvance packed ne ke {before} {after} actor tag checked occurs =
  case locateWordOccurrence {first = transientStart} {end = certifiedFinal (transientTape packed)}
    {tape = certifiedTrace (transientTape packed)} {word = traceWord packed}
    (Fired {before} {afterState = after} ne ke (LAdvance actor) tag checked) occurs (transientWordEvidence packed) of
      (ordinal ** (site, located)) => observe ordinal located
        (stampOfAdvance packed ordinal actor (cong (\maybeAction => maybeAction >>= advanceOnly) site))
  where
    0 observe : (ordinal : Nat) -> wordSourceAt ordinal (certifiedTrace (transientTape packed)) = before ->
      (stamp : TransientAdvanceStamp packed actor ordinal) -> (i : Nat ** s : TransientAdvanceStamp packed actor i **
        lookupFiber @{ne} actor (registry before) = Just (transientAdvanceFiber s))
    observe ordinal located stamp = (ordinal ** stamp **
      trans (lookupFiberDecEqCoherent ne transientNames actor (registry before))
        (trans (cong (\state => lookupFiber @{transientNames} actor (registry state)) (sym located))
          (readTransientAdvance packed stamp)))

private
0 noTransientUnloadLabels : (packed : Bool) -> nonUnloadWord (traceWord packed) = True
noTransientUnloadLabels False = Refl
noTransientUnloadLabels True = Refl

export
0 transientNoUnload : (packed : Bool) -> (actor : Nat) -> NoParentUnload actor (certifiedTrace (transientTape packed))
transientNoUnload packed actor = wordNoUnload {first = transientStart} {end = certifiedFinal (transientTape packed)}
  {trace = certifiedTrace (transientTape packed)} {actions = traceWord packed} actor
  (transientWordEvidence packed) (noTransientUnloadLabels packed)

export
0 transientDiscipline : RegistrationDiscipline transientProtocol transientNames (certifiedTrace (transientTape False))
transientDiscipline = disciplineFromOccurrences {first = transientStart} {end = certifiedFinal (transientTape False)}
  {tape = certifiedTrace (transientTape False)} {actions = traceWord False} {nameEq = transientNames} {keyEq = transientKeys}
  transientProtocol (transientWordEvidence False) licenseTransientOccurrence noTransientRecovery

export
0 transientAlignment : (packed : Bool) -> AlignedTransitions Nat Bool Unit Unit (const Unit)
  transientNames transientKeys (certifiedTrace (transientTape packed))
transientAlignment packed = wordAligned {actions = traceWord packed}
  {tape = certifiedTrace (transientTape packed)} (transientWordEvidence packed)

private
0 transientBirthOrdinal : Bool -> Nat -> Nat
transientBirthOrdinal _ Z = 0
transientBirthOrdinal packed (S Z) = if packed then 5 else 2
transientBirthOrdinal packed (S (S Z)) = if packed then 1 else 6
transientBirthOrdinal _ (S (S (S Z))) = 9
transientBirthOrdinal _ (S (S (S (S _)))) = 0

private
0 transientRawBirthAt : (packed : Bool) -> (actor, ordinal : Nat) ->
  rawInsertionNameAt Nat Bool Unit Unit (const Unit) ordinal (certifiedTrace (transientTape packed)) = Just actor ->
  ordinal = transientBirthOrdinal packed actor
transientRawBirthAt False _ Z seen = case seen of Refl => Refl
transientRawBirthAt False _ (S Z) seen = void (nothingIsNotJust seen)
transientRawBirthAt False _ (S (S Z)) seen = case seen of Refl => Refl
transientRawBirthAt False _ (S (S (S Z))) seen = void (nothingIsNotJust seen)
transientRawBirthAt False _ (S (S (S (S Z)))) seen = void (nothingIsNotJust seen)
transientRawBirthAt False _ (S (S (S (S (S Z))))) seen = void (nothingIsNotJust seen)
transientRawBirthAt False _ (S (S (S (S (S (S Z)))))) seen = case seen of Refl => Refl
transientRawBirthAt False _ (S (S (S (S (S (S (S Z))))))) seen = void (nothingIsNotJust seen)
transientRawBirthAt False _ (S (S (S (S (S (S (S (S Z)))))))) seen = void (nothingIsNotJust seen)
transientRawBirthAt False _ (S (S (S (S (S (S (S (S (S Z))))))))) seen = case seen of Refl => Refl
transientRawBirthAt False _ (S (S (S (S (S (S (S (S (S (S Z)))))))))) seen = void (nothingIsNotJust seen)
transientRawBirthAt False _ (S (S (S (S (S (S (S (S (S (S (S Z))))))))))) seen = void (nothingIsNotJust seen)
transientRawBirthAt False _ (S (S (S (S (S (S (S (S (S (S (S (S Z)))))))))))) seen = void (nothingIsNotJust seen)
transientRawBirthAt False _ (S (S (S (S (S (S (S (S (S (S (S (S (S more))))))))))))) seen = void (nothingIsNotJust seen)
transientRawBirthAt True _ Z seen = case seen of Refl => Refl
transientRawBirthAt True _ (S Z) seen = case seen of Refl => Refl
transientRawBirthAt True _ (S (S Z)) seen = void (nothingIsNotJust seen)
transientRawBirthAt True _ (S (S (S Z))) seen = void (nothingIsNotJust seen)
transientRawBirthAt True _ (S (S (S (S Z)))) seen = void (nothingIsNotJust seen)
transientRawBirthAt True _ (S (S (S (S (S Z))))) seen = case seen of Refl => Refl
transientRawBirthAt True _ (S (S (S (S (S (S Z)))))) seen = void (nothingIsNotJust seen)
transientRawBirthAt True _ (S (S (S (S (S (S (S Z))))))) seen = void (nothingIsNotJust seen)
transientRawBirthAt True _ (S (S (S (S (S (S (S (S Z)))))))) seen = void (nothingIsNotJust seen)
transientRawBirthAt True _ (S (S (S (S (S (S (S (S (S Z))))))))) seen = case seen of Refl => Refl
transientRawBirthAt True _ (S (S (S (S (S (S (S (S (S (S Z)))))))))) seen = void (nothingIsNotJust seen)
transientRawBirthAt True _ (S (S (S (S (S (S (S (S (S (S (S Z))))))))))) seen = void (nothingIsNotJust seen)
transientRawBirthAt True _ (S (S (S (S (S (S (S (S (S (S (S (S Z)))))))))))) seen = void (nothingIsNotJust seen)
transientRawBirthAt True _ (S (S (S (S (S (S (S (S (S (S (S (S (S more))))))))))))) seen = void (nothingIsNotJust seen)

export
0 transientUniqueNames : (packed : Bool) ->
  UniqueRawNameInsertions Nat Bool Unit Unit (const Unit) transientNames transientKeys (certifiedTrace (transientTape packed))
transientUniqueNames packed = MkUniqueRawNameInsertions
  (\n, leftParent, rightParent, leftComponent, rightComponent, left, right =>
    trans (transientRawBirthAt packed n (locatedActionOrdinal left)
      (rawInsertionNameAtLocated Nat Bool Unit Unit (const Unit) (certifiedTrace (transientTape packed))
        n leftParent leftComponent left))
      (sym (transientRawBirthAt packed n (locatedActionOrdinal right)
        (rawInsertionNameAtLocated Nat Bool Unit Unit (const Unit) (certifiedTrace (transientTape packed))
          n rightParent rightComponent right))))

private
0 packedCut : Nat -> TransientState
packedCut at = wordSourceAt at (certifiedTrace (transientTape True))

private
0 packedFirstYield : lookupFiber @{transientNames} 0 (registry (packedCut 5)) = Just (transientRootFiber False)
packedFirstYield = Refl

private
0 packedSecondYield : lookupFiber @{transientNames} 0 (registry (packedCut 9)) = Just (transientRootFiber True)
packedSecondYield = Refl

private
0 licenseObservedPacked : (ordinal : Nat) -> Maybe (Action Nat Bool (const Unit) Unit Unit) -> Type
licenseObservedPacked ordinal Nothing = Unit
licenseObservedPacked ordinal (Just action) = RegistrationStepProvenance transientProtocol transientNames action (packedCut ordinal)

private
0 packedLicenseFirst : licenseObservedPacked 5 (wordActionAt 5 (traceWord True))
packedLicenseFirst = MkParentRegistrationYield {state = packedCut 5} (transientRootFiber False) packedFirstYield
  parentYield [parentYield] id EmptyView Refl Here 0 1 Refl Refl 0 Refl Refl

private
0 secondTransientLicense : {state : TransientState} ->
  lookupFiber @{transientNames} 0 (registry state) = Just (transientRootFiber True) ->
  ParentRegistrationYield transientProtocol transientNames 0 reservoir state
secondTransientLicense {state} found = MkParentRegistrationYield {state} (transientRootFiber True) found
  parentYield [] (pushLocalUndo @{transientKeys} emptySpec id id) EmptyView Refl Here 0 1 Refl Refl 0 Refl Refl

private
0 packedLicenseSecond : licenseObservedPacked 9 (wordActionAt 9 (traceWord True))
packedLicenseSecond = secondTransientLicense {state = packedCut 9} packedSecondYield

private
0 packedLicensesAt : (ordinal : Nat) -> licenseObservedPacked ordinal (wordActionAt ordinal (traceWord True))
packedLicensesAt 0 = (0 ** Refl)
packedLicensesAt 1 = (1 ** Refl)
packedLicensesAt 2 = ()
packedLicensesAt 3 = ()
packedLicensesAt 4 = ()
packedLicensesAt 5 = packedLicenseFirst
packedLicensesAt 6 = ()
packedLicensesAt 7 = ()
packedLicensesAt 8 = ()
packedLicensesAt 9 = packedLicenseSecond
packedLicensesAt 10 = ()
packedLicensesAt 11 = ()
packedLicensesAt 12 = ()
packedLicensesAt (S (S (S (S (S (S (S (S (S (S (S (S (S _))))))))))))) = ()

private
0 licensePackedOccurrence : {before, after : TransientState} -> (step : Transition before after) ->
  OccursIn step (certifiedTrace (transientTape True)) ->
  RegistrationStepProvenance transientProtocol transientNames (transitionAction step) before
licensePackedOccurrence step occurs = case locateWordOccurrence
  {first = transientStart} {end = certifiedFinal (transientTape True)} {tape = certifiedTrace (transientTape True)}
  {word = traceWord True} step occurs (transientWordEvidence True) of
    (ordinal ** (site, cut)) => transfer ordinal site cut
  where
    0 transfer : (ordinal : Nat) -> wordActionAt ordinal (traceWord True) = Just (transitionAction step) ->
      packedCut ordinal = before -> RegistrationStepProvenance transientProtocol transientNames (transitionAction step) before
    transfer ordinal site cut = replace
      {p = RegistrationStepProvenance transientProtocol transientNames (transitionAction step)} cut
      (replace {p = licenseObservedPacked ordinal} site (packedLicensesAt ordinal))

private
0 noPackedRecovery : wordNeverRecovers (transientWordEvidence True) = True
noPackedRecovery = Refl

export
0 packedDiscipline : RegistrationDiscipline transientProtocol transientNames (certifiedTrace (transientTape True))
packedDiscipline = disciplineFromOccurrences {first = transientStart} {end = certifiedFinal (transientTape True)}
  {tape = certifiedTrace (transientTape True)} {actions = traceWord True} {nameEq = transientNames} {keyEq = transientKeys}
  transientProtocol (transientWordEvidence True) licensePackedOccurrence noPackedRecovery

export
0 packedBirthRoles : birthRoles transientNames transientKeys 0 False (certifiedTrace (transientTape True)) = [True, False, False]
packedBirthRoles = Refl

public export
transientRows : Bool -> List (Nat, Bool, RegistrationGeneration Nat)
transientRows False = [(4, False, MkRegistrationGeneration 1 2), (5, True, MkRegistrationGeneration 1 2),
  (11, False, MkRegistrationGeneration 3 9), (12, True, MkRegistrationGeneration 3 9)]
transientRows True = [(7, False, MkRegistrationGeneration 1 5), (8, True, MkRegistrationGeneration 1 5),
  (11, False, MkRegistrationGeneration 3 9), (12, True, MkRegistrationGeneration 3 9)]

export
0 transientRoster : (packed : Bool) ->
  l3r13ControlRoster transientNames 0 [] (certifiedTrace (transientTape packed)) = transientRows packed
transientRoster False = Refl
transientRoster True = Refl


private
transientRootFlags : Bool -> List Bool
transientRootFlags False = [True, False, False, False, False, False, True, True, True, False, False, False, False]
transientRootFlags True = [True, True, True, True, False, False, False, False, False, False, False, False, False]

private
0 observeTransientFlags : (packed : Bool) -> rootFlags transientNames (certifiedTrace (transientTape packed)) = transientRootFlags packed
observeTransientFlags False = Refl
observeTransientFlags True = Refl

private
0 rootsFromFlags : (packed : Bool) -> rootProjection transientNames (certifiedTrace (transientTape packed)) =
  selectFlagged (transientRootFlags packed) (traceWord packed)
rootsFromFlags packed = trans (rootWordByFlags {word = traceWord packed}
  {tape = certifiedTrace (transientTape packed)} (transientWordEvidence packed))
  (cong (\flags => selectFlagged flags (traceWord packed)) (observeTransientFlags packed))

private
0 selectSameRoots : selectFlagged (transientRootFlags False) (traceWord False) = selectFlagged (transientRootFlags True) (traceWord True)
selectSameRoots = Refl


private
0 agreeFromFlags : (left, right : Bool) ->
  selectFlagged (transientRootFlags left) (traceWord left) = selectFlagged (transientRootFlags right) (traceWord right) ->
  rootProjection transientNames (certifiedTrace (transientTape left)) = rootProjection transientNames (certifiedTrace (transientTape right))
agreeFromFlags left right exact = trans (rootsFromFlags left) (trans exact (sym (rootsFromFlags right)))

export
0 transientRootProjectionsAgree : rootProjection transientNames (certifiedTrace (transientTape False)) =
  rootProjection transientNames (certifiedTrace (transientTape True))
transientRootProjectionsAgree = agreeFromFlags False True selectSameRoots
