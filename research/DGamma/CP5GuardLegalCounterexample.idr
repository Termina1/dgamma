module DGamma.CP5GuardLegalCounterexample

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluencePaperCounterexample
import DGamma.CP5ConfluencePaperCounterexampleNative
import DGamma.CP5GuardLegalIndependent
import DGamma.Metatheory
import Data.List.Elem

import Data.Maybe

import Decidable.Equality

%default total
%unbound_implicits off

||| A chooses its inverse at the actual origin. Both choices fix 0 and 1;
||| the second choice changes 2, which none of the six source labels reach.
public export
savedUndo : Ambient -> CounterLocal -> CounterLocal
savedUndo One (MkLocalState Two row) = MkLocalState Zero row
savedUndo One (MkLocalState Zero row) = MkLocalState Zero row
savedUndo One (MkLocalState One row) = MkLocalState One row
savedUndo Zero input = input
savedUndo Two input = input

runA : DepValues Void NoValues [] -> CounterLocal -> Either Void (CounterLocal, CounterLocal -> CounterLocal)
runA NoDepValues input = Right (input, savedUndo (localWorld input))

0 sameOrUndo : (input : CounterLocal) -> savedUndo (localWorld input) input = input
sameOrUndo (MkLocalState Zero _) = Refl
sameOrUndo (MkLocalState One _) = Refl
sameOrUndo (MkLocalState Two _) = Refl

0 witnessA : {auto keyEq : DecEq Void} -> (capability : DepValues Void NoValues []) ->
  (before, after : CounterLocal) -> (undo : CounterLocal -> CounterLocal) ->
  runA capability before = Right (after, undo) ->
  normalizeLocal @{keyEq} noKeys before = before -> undo (normalizeLocal @{keyEq} noKeys after) = before
witnessA NoDepValues before before (savedUndo (localWorld before)) Refl canonical =
  trans (cong (savedUndo (localWorld before)) canonical) (sameOrUndo before)

public export
rootA : Component Void NoValues Ambient Void
rootA = MkComponent noKeys noKeys [MkStepEffect Nothing runA witnessA]

public export
rootB : Component Void NoValues Ambient Void
rootB = swapComponent A

public export
nextCut : CounterAction -> CounterState -> CounterState
nextCut action before = case checkedApplyAction @{counterNameEq} @{counterKeyEq} action before of
  Nothing => before
  Just (_, after) => after

public export
insertedA : CounterState
insertedA = nextCut (OInsert 0 Root rootA) emptyRegistryStart

public export
insertedBoth : CounterState
insertedBoth = nextCut (OInsert 1 Root rootB) insertedA

readyAB : CounterState
readyAB = nextCut (LBegin 0) insertedBoth

halfAB : CounterState
halfAB = nextCut (LAdvance 0) readyAB

lastAB : CounterState
lastAB = nextCut (LBegin 1) halfAB

public export
endpointAB : CounterState
endpointAB = nextCut (LAdvance 1) lastAB

public export
0 edge : (before, after : CounterState) -> (action : CounterAction) -> (tag : RuleTag) ->
  checkedApplyAction @{counterNameEq} @{counterKeyEq} action before = Just (tag, after) ->
  Transition before after
edge before after action tag ran = Fired counterNameEq counterKeyEq action tag ran

public export
0 guardedAB : Transitions emptyRegistryStart endpointAB
guardedAB = MoreTransitions (edge emptyRegistryStart insertedA (OInsert 0 Root rootA) OInsertTag Refl) $
  MoreTransitions (edge insertedA insertedBoth (OInsert 1 Root rootB) OInsertTag Refl) $
  MoreTransitions (edge insertedBoth readyAB (LBegin 0) LBeginTag Refl) $
  MoreTransitions (edge readyAB halfAB (LAdvance 0) LFinishTag Refl) $
  MoreTransitions (edge halfAB lastAB (LBegin 1) LBeginTag Refl) $
  MoreTransitions (edge lastAB endpointAB (LAdvance 1) LFinishTag Refl) NoTransitions

readyBA : CounterState
readyBA = nextCut (LBegin 1) insertedBoth

halfBA : CounterState
halfBA = nextCut (LAdvance 1) readyBA

lastBA : CounterState
lastBA = nextCut (LBegin 0) halfBA

public export
endpointBA : CounterState
endpointBA = nextCut (LAdvance 0) lastBA

public export
0 guardedBA : Transitions emptyRegistryStart endpointBA
guardedBA = MoreTransitions (edge emptyRegistryStart insertedA (OInsert 0 Root rootA) OInsertTag Refl) $
  MoreTransitions (edge insertedA insertedBoth (OInsert 1 Root rootB) OInsertTag Refl) $
  MoreTransitions (edge insertedBoth readyBA (LBegin 1) LBeginTag Refl) $
  MoreTransitions (edge readyBA halfBA (LAdvance 1) LFinishTag Refl) $
  MoreTransitions (edge halfBA lastBA (LBegin 0) LBeginTag Refl) $
  MoreTransitions (edge lastBA endpointBA (LAdvance 0) LFinishTag Refl) NoTransitions

data Card = InsertA | InsertB | BeginA | BeginB | AdvanceA | AdvanceB

cardAction : Card -> CounterAction
cardAction InsertA = OInsert 0 Root rootA
cardAction InsertB = OInsert 1 Root rootB
cardAction BeginA = LBegin 0
cardAction BeginB = LBegin 1
cardAction AdvanceA = LAdvance 0
cardAction AdvanceB = LAdvance 1

cardTag : Card -> RuleTag
cardTag InsertA = OInsertTag
cardTag InsertB = OInsertTag
cardTag BeginA = LBeginTag
cardTag BeginB = LBeginTag
cardTag AdvanceA = LFinishTag
cardTag AdvanceB = LFinishTag

cards : List Card
cards = [InsertA, InsertB, BeginA, BeginB, AdvanceA, AdvanceB]

data CardsOf : {0 before, after : CounterState} -> Transitions before after -> Type where
  EndCards : {0 at : CounterState} -> CardsOf (the (Transitions at at) NoTransitions)
  NextCard : {0 before, middle, after : CounterState} ->
    (card : Card) ->
    {0 checked : checkedApplyAction @{counterNameEq} @{counterKeyEq} (cardAction card) before = Just (cardTag card, middle)} ->
    {0 tail : Transitions middle after} -> CardsOf tail ->
    CardsOf (MoreTransitions (Fired {before} {afterState = middle} counterNameEq counterKeyEq
      (cardAction card) (cardTag card) checked) tail)

0 cardsAB : CardsOf guardedAB
cardsAB = NextCard InsertA $ NextCard InsertB $ NextCard BeginA $ NextCard AdvanceA $
  NextCard BeginB $ NextCard AdvanceB EndCards

0 cardsBA : CardsOf guardedBA
cardsBA = NextCard InsertA $ NextCard InsertB $ NextCard BeginB $ NextCard AdvanceB $
  NextCard BeginA $ NextCard AdvanceA EndCards

0 cardAt : {0 sourceFirst, sourceLast, before, after : CounterState} ->
  {0 source : Transitions sourceFirst sourceLast} -> {0 action : CounterAction} -> {0 tag : RuleTag} ->
  {0 checked : checkedApplyAction @{counterNameEq} @{counterKeyEq} action before = Just (tag, after)} ->
  CardsOf source -> OccursIn (Fired {before} {afterState = after} counterNameEq counterKeyEq action tag checked) source ->
  (card : Card ** (action = cardAction card, tag = cardTag card))
cardAt (NextCard card _) OccursHere = (card ** (Refl, Refl))
cardAt (NextCard _ tail) (OccursLater next) = cardAt tail next

cardToggles : Card -> Bool
cardToggles AdvanceB = True
cardToggles _ = False

toggleIf : Bool -> Ambient -> Ambient
toggleIf True w = swapAmbient A w
toggleIf False w = w

ownerToggles : Nat -> Bool
ownerToggles 1 = True
ownerToggles _ = False

inBand : Ambient -> Bool
inBand Zero = True
inBand One = True
inBand Two = False

DecEq Ambient where
  decEq Zero Zero = Yes Refl
  decEq One One = Yes Refl
  decEq Two Two = Yes Refl
  decEq Zero One = No (\case Refl impossible)
  decEq Zero Two = No (\case Refl impossible)
  decEq One Zero = No (\case Refl impossible)
  decEq One Two = No (\case Refl impossible)
  decEq Two Zero = No (\case Refl impossible)
  decEq Two One = No (\case Refl impossible)

worldCheck : Ambient -> Ambient -> Bool
worldCheck left right = case decEq left right of
  Yes _ => True
  No _ => False

0 worldCheckSound : (left, right : Ambient) -> worldCheck left right = True -> left = right
worldCheckSound left right ok with (decEq left right)
  worldCheckSound left right ok | Yes same = same
  worldCheckSound left right Refl | No _ impossible

emptyEffect : Ambient -> CounterEffects
emptyEffect w = MkEffectState w (\_ => emptyContext)

liveStageOutcome : Nat -> CounterState -> Maybe (Maybe (IteratorStageOutcome Nat Void NoValues Ambient Void))
liveStageOutcome actor state = case lookupFiber @{counterNameEq} actor (registry state) of
  Nothing => Nothing
  Just fiber => case fiberLifecycle fiber of
    Reloading (step :: rest) _ view => Just (iteratorStageOutcomeData counterNameEq counterKeyEq actor fiber
      view step rest (counterProjection state))
    _ => Nothing

undoWorld : Nat -> PartialEffectMap Nat Void NoValues Ambient -> Ambient -> Bool
undoWorld actor undo w = case undo (emptyEffect w) of
  Nothing => False
  Just result => worldCheck (effectAmbient result) (toggleIf (ownerToggles actor) w)

checkYield : Nat -> Maybe (IteratorStageOutcome Nat Void NoValues Ambient Void) -> Bool
checkYield actor (Just (IteratorYielded _ undo _)) = undoWorld actor undo Zero && undoWorld actor undo One
checkYield actor _ = False

checkLiveOutcome : Nat -> Maybe (Maybe (IteratorStageOutcome Nat Void NoValues Ambient Void)) -> Bool
checkLiveOutcome actor Nothing = True
checkLiveOutcome actor (Just outcome) = checkYield actor outcome

checkCursor : Nat -> CounterState -> Bool
checkCursor actor state = checkLiveOutcome actor (liveStageOutcome actor state)

checkCut : CounterState -> Bool
checkCut cut = inBand (worldState cut) && (checkCursor 0 cut && checkCursor 1 cut)

checkDead : CounterState -> Card -> Bool
checkDead cut card = isNothing (checkedApplyAction @{counterNameEq} @{counterKeyEq} (cardAction card) cut)

checkSuccessor : (CounterState -> Bool) -> CounterState -> Card -> Bool
checkSuccessor checkTail cut card = case checkedApplyAction @{counterNameEq} @{counterKeyEq} (cardAction card) cut of
  Nothing => True
  Just (_, after) => worldCheck (worldState after) (toggleIf (cardToggles card) (worldState cut)) && checkTail after

||| Explore all finite schedules, including the opposite root insertion order.
||| A successful check at fuel zero rules out *every* further source card.
checkGraph : Nat -> CounterState -> Bool
checkGraph Z cut = checkCut cut && allRecursive (checkDead cut) cards
checkGraph (S fuel) cut = checkCut cut && allRecursive (checkSuccessor (checkGraph fuel) cut) cards

0 rootGraph : checkGraph 6 emptyRegistryStart = True
rootGraph = Refl

0 cardListed : (card : Card) -> Elem card cards
cardListed InsertA = Here
cardListed InsertB = There Here
cardListed BeginA = There (There Here)
cardListed BeginB = There (There (There Here))
cardListed AdvanceA = There (There (There (There Here)))
cardListed AdvanceB = There (There (There (There (There Here))))

0 leftPass : (left, right : Bool) -> (left && right) = True -> left = True
leftPass True _ _ = Refl
leftPass False _ Refl impossible

0 rightPass : (left, right : Bool) -> (left && right) = True -> right = True
rightPass True _ same = same
rightPass False _ Refl impossible

0 allAt : {a : Type} -> {xs : List a} -> {x : a} -> (test : a -> Bool) ->
  Elem x xs -> allRecursive test xs = True -> test x = True
allAt {x} {xs = x :: rest} test Here allPassed = leftPass (test x) (allRecursive test rest) allPassed
allAt {xs = y :: rest} test (There later) allPassed =
  allAt test later (rightPass (test y) (allRecursive test rest) allPassed)

nextOK : Nat -> CounterState -> Card -> Bool
nextOK Z = checkDead
nextOK (S n) = checkSuccessor (checkGraph n)

0 graphNext : (fuel : Nat) -> (cut : CounterState) -> (card : Card) ->
  checkGraph fuel cut = True -> nextOK fuel cut card = True
graphNext Z cut card good = allAt (nextOK Z cut) (cardListed card)
  (rightPass (checkCut cut) (allRecursive (nextOK Z cut) cards) good)
graphNext (S fuel) cut card good = allAt (nextOK (S fuel) cut) (cardListed card)
  (rightPass (checkCut cut) (allRecursive (nextOK (S fuel) cut) cards) good)

0 graphCurrent : (fuel : Nat) -> (cut : CounterState) -> checkGraph fuel cut = True -> checkCut cut = True
graphCurrent Z cut good = leftPass (checkCut cut) (allRecursive (nextOK Z cut) cards) good
graphCurrent (S fuel) cut good = leftPass (checkCut cut) (allRecursive (nextOK (S fuel) cut) cards) good

0 checkedLive : (cut, after : CounterState) -> (card : Card) ->
  checkedApplyAction @{counterNameEq} @{counterKeyEq} (cardAction card) cut = Just (cardTag card, after) ->
  checkDead cut card = False
checkedLive cut after card fired = rewrite fired in Refl

0 checkedGraphNext : (test : CounterState -> Bool) -> (cut, after : CounterState) -> (card : Card) ->
  checkedApplyAction @{counterNameEq} @{counterKeyEq} (cardAction card) cut = Just (cardTag card, after) ->
  checkSuccessor test cut card =
    (worldCheck (worldState after) (toggleIf (cardToggles card) (worldState cut)) && test after)
checkedGraphNext test cut after card fired = rewrite fired in Refl

0 checkEdge : (fuel : Nat) -> (cut, after : CounterState) -> (card : Card) ->
  checkedApplyAction @{counterNameEq} @{counterKeyEq} (cardAction card) cut = Just (cardTag card, after) ->
  checkGraph fuel cut = True -> (remaining : Nat **
    (checkGraph remaining after = True,
     worldState after = toggleIf (cardToggles card) (worldState cut)))
checkEdge Z cut after card fired good =
  case trans (sym (checkedLive cut after card fired)) (graphNext Z cut card good) of
    Refl impossible
checkEdge (S fuel) cut after card fired good =
  (fuel ** (rightPass worldOK (checkGraph fuel after) bothOK,
    worldCheckSound (worldState after) (toggleIf (cardToggles card) (worldState cut))
      (leftPass worldOK (checkGraph fuel after) bothOK)))
  where
    worldOK : Bool
    worldOK = worldCheck (worldState after) (toggleIf (cardToggles card) (worldState cut))

    0 bothOK : (worldOK && checkGraph fuel after) = True
    bothOK = trans (sym (checkedGraphNext (checkGraph fuel) cut after card fired))
      (graphNext (S fuel) cut card good)

0 readEdge : {0 end, cut, after : CounterState} -> {0 source : Transitions emptyRegistryStart end} ->
  {0 action : CounterAction} -> {0 tag : RuleTag} ->
  CardsOf source -> (fuel : Nat) -> checkGraph fuel cut = True ->
  GuardLegalMove counterNameEq counterKeyEq source action tag cut after ->
  (remaining : Nat ** (card : Card **
    (checkGraph remaining after = True, action = cardAction card,
      worldState after = toggleIf (cardToggles card) (worldState cut))))
readEdge {cut} {after} supported fuel good (CheckedGuardMove occurs checked) =
  case cardAt supported occurs of
    (card ** (Refl, Refl)) => case checkEdge fuel cut after card checked good of
      (remaining ** (valid, ambient)) => (remaining ** (card ** (valid, Refl, ambient)))

0 reachedChecked : {0 end, cut : CounterState} -> {0 source : Transitions emptyRegistryStart end} ->
  CardsOf source -> GuardLegalCut counterNameEq counterKeyEq source cut ->
  (fuel : Nat ** checkGraph fuel cut = True)
reachedChecked supported GuardOrigin = (6 ** rootGraph)
reachedChecked supported (GuardReached prev edge) = case reachedChecked supported prev of
  (fuel ** valid) => case readEdge supported fuel valid edge of
    (remaining ** (_ ** (good, _, _))) => (remaining ** good)

actionToggles : CounterAction -> Bool
actionToggles (LAdvance 1) = True
actionToggles _ = False

0 cardReadback : (card : Card) -> actionToggles (cardAction card) = cardToggles card
cardReadback InsertA = Refl
cardReadback InsertB = Refl
cardReadback BeginA = Refl
cardReadback BeginB = Refl
cardReadback AdvanceA = Refl
cardReadback AdvanceB = Refl

0 moveWorld : {0 end, cut, after : CounterState} -> {0 source : Transitions emptyRegistryStart end} ->
  {0 action : CounterAction} -> {0 tag : RuleTag} ->
  CardsOf source -> GuardLegalCut counterNameEq counterKeyEq source cut ->
  GuardLegalMove counterNameEq counterKeyEq source action tag cut after ->
  worldState after = toggleIf (actionToggles action) (worldState cut)
moveWorld {cut} {action} supported reached edge = case reachedChecked supported reached of
  (fuel ** valid) => case readEdge supported fuel valid edge of
    (_ ** (card ** (_, readback, ambient))) => trans ambient (cong (\toggles => toggleIf toggles (worldState cut))
      (sym (trans (cong actionToggles readback) (cardReadback card))))

0 toggleCommute : (left, right : Bool) -> (w : Ambient) ->
  toggleIf right (toggleIf left w) = toggleIf left (toggleIf right w)
toggleCommute False False _ = Refl
toggleCommute False True _ = Refl
toggleCommute True False _ = Refl
toggleCommute True True _ = Refl

0 guardedCommutation : {0 final, cut, afterL, afterR, endLR, endRL : CounterState} ->
  {0 source : Transitions emptyRegistryStart final} -> {0 left, right : CounterAction} -> {0 lTag, rTag : RuleTag} ->
  CardsOf source -> GuardLegalCut counterNameEq counterKeyEq source cut ->
  GuardLegalMove counterNameEq counterKeyEq source left lTag cut afterL ->
  GuardLegalMove counterNameEq counterKeyEq source right rTag afterL endLR ->
  GuardLegalMove counterNameEq counterKeyEq source right rTag cut afterR ->
  GuardLegalMove counterNameEq counterKeyEq source left lTag afterR endRL ->
  EffectStateRelated counterKeyEq (counterProjection endLR) (counterProjection endRL)
guardedCommutation {cut} {left} {right} supported path l rAfter lAfter r = ambientImpliesEffectAgreement $
  trans (moveWorld supported (GuardReached path l) rAfter) $
    trans (cong (toggleIf (actionToggles right)) (moveWorld supported path l)) $
    trans (toggleCommute (actionToggles left) (actionToggles right) (worldState cut)) $
    trans (sym (cong (toggleIf (actionToggles left)) (moveWorld supported path lAfter))) $
      sym (moveWorld supported (GuardReached path lAfter) r)

0 advanceActor : {0 end, cut, after : CounterState} -> {0 actor : Nat} -> {0 tag : RuleTag} ->
  {0 source : Transitions emptyRegistryStart end} -> CardsOf source ->
  GuardLegalMove counterNameEq counterKeyEq source (LAdvance actor) tag cut after -> Either (actor = 0) (actor = 1)
advanceActor supported (CheckedGuardMove occurs _) = case cardAt supported occurs of
  (AdvanceA ** (Refl, _)) => Left Refl
  (AdvanceB ** (Refl, _)) => Right Refl

0 reachedCutCheck : {0 end, cut : CounterState} -> {0 source : Transitions emptyRegistryStart end} ->
  CardsOf source -> GuardLegalCut counterNameEq counterKeyEq source cut -> checkCut cut = True
reachedCutCheck {cut} supported path = case reachedChecked supported path of
  (fuel ** valid) => graphCurrent fuel cut valid

0 reachedActorCheck : {0 end, cut : CounterState} -> {0 source : Transitions emptyRegistryStart end} ->
  (actor : Nat) -> Either (actor = 0) (actor = 1) ->
  CardsOf source -> GuardLegalCut counterNameEq counterKeyEq source cut -> checkCursor actor cut = True
reachedActorCheck {cut} _ (Left Refl) supported path = leftPass (checkCursor 0 cut) (checkCursor 1 cut)
  (rightPass (inBand (worldState cut)) (checkCursor 0 cut && checkCursor 1 cut)
    (reachedCutCheck supported path))
reachedActorCheck {cut} _ (Right Refl) supported path = rightPass (checkCursor 0 cut) (checkCursor 1 cut)
  (rightPass (inBand (worldState cut)) (checkCursor 0 cut && checkCursor 1 cut)
    (reachedCutCheck supported path))
reachedActorCheck (S (S _)) (Left Refl) _ _ impossible
reachedActorCheck (S (S _)) (Right Refl) _ _ impossible

0 reachedBand : {0 end, cut : CounterState} -> {0 source : Transitions emptyRegistryStart end} ->
  CardsOf source -> GuardLegalCut counterNameEq counterKeyEq source cut -> inBand (worldState cut) = True
reachedBand {cut} supported path = leftPass (inBand (worldState cut)) (checkCursor 0 cut && checkCursor 1 cut)
  (reachedCutCheck supported path)

0 noVoidRows : (table : CoeffectContext Void NoValues) -> table = emptyContext
noVoidRows (MkCoeffectContext [] UniqueNil) = Refl
noVoidRows (MkCoeffectContext (Bind never _ :: _) _) = void never

0 concreteOutcome : {0 cut : CounterState} ->
  {0 actor : Nat} -> {0 component : Component Void NoValues Ambient Void} ->
  {0 view : View Nat (dependencies (componentDependencies component))} ->
  {0 step : StepEffect Void NoValues Ambient Void (dependencies (componentDependencies component))
    (componentProvisions component)} ->
  {0 rest : List (StepEffect Void NoValues Ambient Void (dependencies (componentDependencies component))
    (componentProvisions component))} ->
  GuardLiveCursor counterNameEq actor component view step rest cut ->
  liveStageOutcome actor cut = Just (iteratorStageOutcomeComponentData counterNameEq counterKeyEq actor
    component view step rest (counterProjection cut))
concreteOutcome (GuardCursorAt found) = rewrite found in Refl

0 undoWorldAt : (actor : Nat) -> (undo : PartialEffectMap Nat Void NoValues Ambient) ->
  (w : Ambient) -> undoWorld actor undo w = True ->
  (result : CounterEffects ** (undo (emptyEffect w) = Just result,
    effectAmbient result = toggleIf (ownerToggles actor) w))
undoWorldAt actor undo w ok with (undo (emptyEffect w))
  undoWorldAt actor undo w Refl | Nothing impossible
  undoWorldAt actor undo w ok | Just result =
    (result ** (Refl, worldCheckSound (effectAmbient result) (toggleIf (ownerToggles actor) w) ok))

0 undoInBand : (actor : Nat) -> (undo : PartialEffectMap Nat Void NoValues Ambient) ->
  (w : Ambient) -> inBand w = True -> (undoWorld actor undo Zero && undoWorld actor undo One) = True ->
  (result : CounterEffects ** (undo (emptyEffect w) = Just result,
    effectAmbient result = toggleIf (ownerToggles actor) w))
undoInBand actor undo Zero _ checked = undoWorldAt actor undo Zero
  (leftPass (undoWorld actor undo Zero) (undoWorld actor undo One) checked)
undoInBand actor undo One _ checked = undoWorldAt actor undo One
  (rightPass (undoWorld actor undo Zero) (undoWorld actor undo One) checked)
undoInBand actor undo Two Refl _ impossible

0 liftWorldCompare : (actor : Nat) -> (provision : CoeffectSpec Void) ->
  (undo : LocalState Void NoValues Ambient provision -> LocalState Void NoValues Ambient provision) ->
  (probe : CounterEffects) ->
  map effectAmbient (yieldedInverseEffectMap counterNameEq counterKeyEq actor provision undo probe) =
  map effectAmbient (yieldedInverseEffectMap counterNameEq counterKeyEq actor provision undo
    (emptyEffect (effectAmbient probe)))
liftWorldCompare actor provision undo probe = rewrite noVoidRows (effectTables probe actor) in Refl

0 expectedAmbient : (actual : Maybe CounterEffects) -> (w : Ambient) ->
  map effectAmbient actual = Just w -> (result : CounterEffects ** (actual = Just result, effectAmbient result = w))
expectedAmbient Nothing w Refl impossible
expectedAmbient (Just result) w equality = (result ** (Refl, justInjective equality))
  where
    0 justInjective : {x, y : Ambient} -> Just x = Just y -> x = y
    justInjective Refl = Refl

0 liftUndoInBand : (actor : Nat) -> (provision : CoeffectSpec Void) ->
  (undo : LocalState Void NoValues Ambient provision -> LocalState Void NoValues Ambient provision) ->
  (probe : CounterEffects) -> inBand (effectAmbient probe) = True ->
  (undoWorld actor (yieldedInverseEffectMap counterNameEq counterKeyEq actor provision undo) Zero &&
   undoWorld actor (yieldedInverseEffectMap counterNameEq counterKeyEq actor provision undo) One) = True ->
  (result : CounterEffects **
    (yieldedInverseEffectMap counterNameEq counterKeyEq actor provision undo probe = Just result,
      effectAmbient result = toggleIf (ownerToggles actor) (effectAmbient probe)))
liftUndoInBand actor provision undo probe band checked =
  case undoInBand actor (yieldedInverseEffectMap counterNameEq counterKeyEq actor provision undo)
    (effectAmbient probe) band checked of
    (sample ** (didUndo, ambient)) => expectedAmbient
      (yieldedInverseEffectMap counterNameEq counterKeyEq actor provision undo probe)
      (toggleIf (ownerToggles actor) (effectAmbient probe))
      (trans (liftWorldCompare actor provision undo probe)
        (trans (cong (map effectAmbient) didUndo) (cong Just ambient)))

data ObservedYield : Nat -> CounterEffects -> IteratorContinuation Void NoValues Ambient Void ->
  Maybe (IteratorStageOutcome Nat Void NoValues Ambient Void) -> Type where
  SawYield : {0 actor : Nat} -> {0 probe, after, restored : CounterEffects} ->
    {0 rest : IteratorContinuation Void NoValues Ambient Void} ->
    {0 undo : PartialEffectMap Nat Void NoValues Ambient} ->
    (0 didUndo : undo probe = Just restored) ->
    (0 delta : effectAmbient restored = toggleIf (ownerToggles actor) (effectAmbient probe)) ->
    ObservedYield actor probe rest (Just (IteratorYielded after undo rest))

0 observeStageOutcome : (actor : Nat) -> (component : Component Void NoValues Ambient Void) ->
  (view : View Nat (dependencies (componentDependencies component))) ->
  (step : StepEffect Void NoValues Ambient Void (dependencies (componentDependencies component))
    (componentProvisions component)) ->
  (rest : List (StepEffect Void NoValues Ambient Void (dependencies (componentDependencies component))
    (componentProvisions component))) ->
  (origin, probe : CounterEffects) -> inBand (effectAmbient probe) = True ->
  checkYield actor (iteratorStageOutcomeComponentData counterNameEq counterKeyEq actor component view step rest origin) = True ->
  ObservedYield actor probe (MkIteratorContinuation rest)
    (iteratorStageOutcomeComponentData counterNameEq counterKeyEq actor component view step rest origin)
observeStageOutcome actor component view step rest origin probe band ok
  with (resolveEffectValues @{counterKeyEq} (dependencies (componentDependencies component)) view origin)
  observeStageOutcome actor component view step rest origin probe band Refl | Nothing impossible
  observeStageOutcome actor component view step rest origin probe band ok | Just cap
    with (runStepEffect step cap (MkLocalState (effectAmbient origin)
      (restrictOwnedPreservingOrder @{counterKeyEq} (componentProvisions component) (effectTables origin actor))))
    observeStageOutcome actor component view step rest origin probe band Refl | Just cap | Left err impossible
    observeStageOutcome actor component view step rest origin probe band ok | Just cap | Right (after, undo) =
      case liftUndoInBand actor (componentProvisions component) undo probe band ok of
        (restored ** (didUndo, delta)) => SawYield didUndo delta

0 observedAgree : {0 actor : Nat} -> {0 probe : CounterEffects} ->
  {0 continuation : IteratorContinuation Void NoValues Ambient Void} ->
  {0 left, right : Maybe (IteratorStageOutcome Nat Void NoValues Ambient Void)} ->
  ObservedYield actor probe continuation left -> ObservedYield actor probe continuation right ->
  YieldAgreementAt counterKeyEq probe left right
observedAgree (SawYield checkedL deltaL) (SawYield checkedR deltaR) = GuardBothYielded Refl $
  rewrite checkedL in rewrite checkedR in
    PartialDefined (ambientImpliesEffectAgreement (trans deltaL (sym deltaR)))

0 reachedYield : {0 end, cut, probe : CounterState} -> {0 source : Transitions emptyRegistryStart end} ->
  {0 actor : Nat} -> {0 component : Component Void NoValues Ambient Void} ->
  {0 view : View Nat (dependencies (componentDependencies component))} ->
  {0 step : StepEffect Void NoValues Ambient Void (dependencies (componentDependencies component))
    (componentProvisions component)} ->
  {0 rest : List (StepEffect Void NoValues Ambient Void (dependencies (componentDependencies component))
    (componentProvisions component))} ->
  CardsOf source -> GuardLegalCut counterNameEq counterKeyEq source cut ->
  GuardLegalCut counterNameEq counterKeyEq source probe -> Either (actor = 0) (actor = 1) ->
  GuardLiveCursor counterNameEq actor component view step rest cut ->
  ObservedYield actor (counterProjection probe) (MkIteratorContinuation rest)
    (iteratorStageOutcomeComponentData counterNameEq counterKeyEq actor component view step rest (counterProjection cut))
reachedYield {cut} {probe} {actor} {component} {view} {step} {rest} supported path input actorKnown cursor =
  observeStageOutcome actor component view step rest (counterProjection cut) (counterProjection probe)
    (reachedBand supported input) checked
  where
    0 checked : checkYield actor (iteratorStageOutcomeComponentData counterNameEq counterKeyEq actor component
      view step rest (counterProjection cut)) = True
    checked = replace {p = \outcome => checkLiveOutcome actor outcome = True}
      (concreteOutcome cursor) (reachedActorCheck actor actorKnown supported path)

0 independenceFromCards : {0 end : CounterState} -> {0 source : Transitions emptyRegistryStart end} ->
  CardsOf source -> GuardLegalIndependent counterNameEq counterKeyEq source
independenceFromCards supported = MkGuardLegalIndependent
  (\path, _, a, ab, b, ba => guardedCommutation supported path a ab b ba)
  (\path, input, _, foreignMove, advanceHere, _, cursorHere, cursorThere =>
    let 0 who = advanceActor supported advanceHere in
    observedAgree (reachedYield supported (GuardReached path foreignMove) input who cursorThere)
      (reachedYield supported path input who cursorHere))

public export
0 guardedABIndependent : GuardLegalIndependent counterNameEq counterKeyEq guardedAB
guardedABIndependent = independenceFromCards cardsAB

public export
0 guardedBAIndependent : GuardLegalIndependent counterNameEq counterKeyEq guardedBA
guardedBAIndependent = independenceFromCards cardsBA

lifecycleUndoWorld : {0 deps : List Void} -> {0 provision : CoeffectSpec Void} ->
  Ambient -> Lifecycle Void NoValues Ambient Void Nat deps provision -> Maybe Ambient
lifecycleUndoWorld probe (Active undo _) = Just (localWorld (undo (MkLocalState probe emptyOwned)))
lifecycleUndoWorld probe _ = Nothing

public export
activeUndoWorld : Ambient -> Maybe (Fiber Nat Void NoValues Ambient Void) -> Maybe Ambient
activeUndoWorld probe Nothing = Nothing
activeUndoWorld probe (Just fiber) = lifecycleUndoWorld probe (fiberLifecycle fiber)

0 observeLifecycleUndo : {0 chi : NameBijection Nat} ->
  {0 deps : List Void} -> {0 provision : CoeffectSpec Void} ->
  {0 left, right : Lifecycle Void NoValues Ambient Void Nat deps provision} ->
  (probe : Ambient) -> LifecycleRelatedBy chi left right ->
  lifecycleUndoWorld probe left = lifecycleUndoWorld probe right
observeLifecycleUndo probe (RenamedInactive _) = Refl
observeLifecycleUndo probe (RenamedReloading _ _ _) = Refl
observeLifecycleUndo probe (RenamedUnloading _ _ _) = Refl
observeLifecycleUndo probe (RenamedActive stable _) =
  cong Just (localAmbientExact (stable (MkLocalState probe emptyOwned)))

public export
0 observeRelatedUndo : {0 chi : NameBijection Nat} ->
  {0 left, right : Maybe (Fiber Nat Void NoValues Ambient Void)} ->
  (probe : Ambient) -> MaybeFiberRelatedBy chi left right ->
  activeUndoWorld probe left = activeUndoWorld probe right
observeRelatedUndo probe RenamedAbsent = Refl
observeRelatedUndo probe (RenamedPresent (RenamedFibers _ _ _ _ _ _ _ _ _ _ lifecycle)) =
  observeLifecycleUndo probe lifecycle

public export
lookupCounter : CounterState -> Nat -> Maybe (Fiber Nat Void NoValues Ambient Void)
lookupCounter state actor = lookupFiber @{counterNameEq} actor (registry state)

public export
0 noActiveCounterObservation : (actor : Nat) ->
  ((probe : Ambient) -> activeUndoWorld probe (lookupCounter endpointAB 0) =
    activeUndoWorld probe (lookupCounter endpointBA actor)) -> Void
noActiveCounterObservation 0 agrees = case agrees Two of Refl impossible
noActiveCounterObservation 1 agrees = case agrees Zero of Refl impossible
noActiveCounterObservation (S (S later)) agrees = case agrees Zero of Refl impossible

||| The only unavailable probe is Two. At that input the same root A's
||| two stored accumulators disagree; a name bijection cannot repair it.
public export
0 guardedEndpointsNotRelated : (chi : NameBijection Nat) ->
  Not (SystemEquivalentByRenaming Nat Void Ambient Void NoValues counterNameEq counterKeyEq chi endpointAB endpointBA)
guardedEndpointsNotRelated chi related = noActiveCounterObservation (renameForward chi 0)
  (\probe => observeRelatedUndo probe (renamedControls related 0))

public export
0 guardedEffectsAgree : EffectStateRelated counterKeyEq (counterProjection endpointAB) (counterProjection endpointBA)
guardedEffectsAgree = ambientImpliesEffectAgreement Refl

public export
0 guardedABHealth : (quiet @{counterNameEq} @{counterKeyEq} endpointAB = True, noFailedFibers endpointAB = True)
guardedABHealth = (Refl, Refl)

public export
0 guardedBAHealth : (quiet @{counterNameEq} @{counterKeyEq} endpointBA = True, noFailedFibers endpointBA = True)
guardedBAHealth = (Refl, Refl)

public export
0 noGuardedRetiredAB : (actor : Nat) -> Not (map retired (lookupCounter endpointAB actor) = Just True)
noGuardedRetiredAB 0 bad = case bad of Refl impossible
noGuardedRetiredAB 1 bad = case bad of Refl impossible
noGuardedRetiredAB (S (S later)) bad = case bad of Refl impossible

public export
0 noGuardedRetiredBA : (actor : Nat) -> Not (map retired (lookupCounter endpointBA actor) = Just True)
noGuardedRetiredBA 0 bad = case bad of Refl impossible
noGuardedRetiredBA 1 bad = case bad of Refl impossible
noGuardedRetiredBA (S (S later)) bad = case bad of Refl impossible

||| Literal (19) is stronger than the checked hypothesis. This is the actual
||| A inverse before and after the B forward at Zero, read on probe Two.
public export
0 guardedExampleFailsFullDef19 : Not (
  localWorld (savedUndo (localWorld (localSwap A (MkLocalState Zero emptyOwned))) (MkLocalState Two emptyOwned)) =
  localWorld (savedUndo Zero (MkLocalState Two emptyOwned)))
guardedExampleFailsFullDef19 Refl impossible
