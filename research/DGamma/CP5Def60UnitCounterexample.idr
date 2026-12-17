module DGamma.CP5Def60UnitCounterexample

import DGamma.Core
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.Unified
import DGamma.Effects
import DGamma.CP5PrintedDef60
import DGamma.CP5PrintedSimeq
import DGamma.CP5TrivialAmbient
import Decidable.Equality
import Data.List.Elem
import Data.Maybe

%default total
%unbound_implicits off

-- The distinction is in bound values, not the ambient or binding order.
-- B cycles its own cell. A uses B's bit to choose whether its reversible
-- update swaps two equivalent payloads. At a supplied native origin,
-- moving B first changes A's yielded inverse exactly, but not modulo
-- the paper's coeffect equivalence, even with both keys observable.

public export
BitValue : Bool -> Type
BitValue False = Bool
BitValue True = Maybe Bool

nameEq : DecEq Nat
nameEq = %search

keyEq : DecEq Bool
keyEq = %search

none : CoeffectSpec Bool
none = MkCoeffectSpec [] UniqueNil

one : (k : Bool) -> CoeffectSpec Bool
one k = MkCoeffectSpec [k] (UniqueCons (\case p impossible) UniqueNil)

cell : (k : Bool) -> BitValue k -> CoeffectContext Bool BitValue
cell k bit = MkCoeffectContext [Bind k bit]
  (UniqueCons (\case p impossible) UniqueNil)

cellTable : (k : Bool) -> Maybe (BitValue k) -> CoeffectContext Bool BitValue
cellTable k Nothing = emptyContext
cellTable k (Just value) = cell k value

Local : Bool -> Type
Local k = LocalState Bool BitValue Unit (one k)

cellOwned : (k : Bool) -> Maybe (BitValue k) -> OwnedTable Bool BitValue (one k)
cellOwned k Nothing = emptyOwned
cellOwned k (Just v) = MkOwnedTable (cell k v) (\_, present => present)

local : (k : Bool) -> Unit -> Maybe (BitValue k) -> Local k
local k w v = MkLocalState w (cellOwned k v)

readCell : (k : Bool) -> Local k -> Maybe (BitValue k)
readCell k state = lookupBinding @{keyEq} k (ownedValues (localTable state))

0 readLocal : (k : Bool) -> (w : Unit) -> (v : Maybe (BitValue k)) ->
  readCell k (local k w v) = v
readLocal False w Nothing = Refl
readLocal False w (Just v) = Refl
readLocal True w Nothing = Refl
readLocal True w (Just v) = Refl

0 lookupByList : (k : Bool) -> (table : CoeffectContext Bool BitValue) ->
  lookupBinding @{keyEq} k table = lookupEntries @{keyEq} k (bindings table)
lookupByList k (MkCoeffectContext entries _) = Refl

0 normalizeReadSame : {auto eq : DecEq Bool} -> (k : Bool) -> (s : Local k) ->
  readCell k (normalizeLocal @{eq} (one k) s) = readCell k s
normalizeReadSame @{eq} k s = trans (lookupByList k _)
  (trans (cong (lookupEntries @{keyEq} k) (normalizeLocalBindings @{eq} (one k) s))
    (sym (lookupByList k _)))

0 readRestricted : (k : Bool) -> (w : Unit) -> (value : Maybe (BitValue k)) ->
  readCell k (MkLocalState w
    (restrictOwnedPreservingOrder @{keyEq} (one k) (cellTable k value))) = value
readRestricted k w Nothing = trans (normalizeReadSame @{keyEq} k (local k w Nothing))
  (readLocal k w Nothing)
readRestricted k w (Just value) = trans (normalizeReadSame @{keyEq} k (local k w (Just value)))
  (readLocal k w (Just value))

-- A has three representations: a visible seed and two equivalent payloads.
-- Both versions of its map swap absent with the seed. Only the version
-- selected by a True dependency swaps the two indistinguishable payloads.
AValue : Type
AValue = Maybe (Maybe Bool)

moveA : Bool -> AValue -> AValue
moveA flag Nothing = Just Nothing
moveA flag (Just Nothing) = Nothing
moveA False (Just (Just v)) = Just (Just v)
moveA True (Just (Just v)) = Just (Just (not v))

0 moveATwice : (flag : Bool) -> (v : AValue) -> moveA flag (moveA flag v) = v
moveATwice flag Nothing = Refl
moveATwice flag (Just Nothing) = Refl
moveATwice False (Just (Just v)) = Refl
moveATwice True (Just (Just v)) = cong (Just . Just) (twice v)
  where
    0 twice : (x : Bool) -> not (not x) = x
    twice False = Refl
    twice True = Refl

moveB : Maybe Bool -> Maybe Bool
moveB Nothing = Just False
moveB (Just False) = Just True
moveB (Just True) = Nothing

undoB : Maybe Bool -> Maybe Bool
undoB Nothing = Just True
undoB (Just False) = Nothing
undoB (Just True) = Just False

0 moveBRecovers : (v : Maybe Bool) -> undoB (moveB v) = v
moveBRecovers Nothing = Refl
moveBRecovers (Just False) = Refl
moveBRecovers (Just True) = Refl

-- Each callback copies the ambient directly from its input.
modifyLocal : (k : Bool) -> (Maybe (BitValue k) -> Maybe (BitValue k)) -> Local k -> Local k
modifyLocal k op current = local k (localWorld current) (op (readCell k current))

cellEq : (k : Bool) -> DecEq (Maybe (BitValue k))
cellEq False = %search
cellEq True = %search

sameCell : (k : Bool) -> Maybe (BitValue k) -> Maybe (BitValue k) -> Bool
sameCell k v w = case decEq @{cellEq k} v w of
  Yes _ => True
  No _ => False

0 sameCellRefl : (k : Bool) -> (v : Maybe (BitValue k)) -> sameCell k v v = True
sameCellRefl k v with (decEq @{cellEq k} v v)
  sameCellRefl k v | Yes _ = Refl
  sameCellRefl k v | No contra = void (contra Refl)

-- On the exact forward result restore the original proof-bearing owned
-- table. Elsewhere the same inverse acts on the probe's owned cell.
undoLocal : (k : Bool) -> (f, g : Maybe (BitValue k) -> Maybe (BitValue k)) ->
  Local k -> Local k -> Local k
undoLocal k f g original probe = MkLocalState (localWorld probe) $
  if sameCell k (readCell k probe) (f (readCell k original))
    then localTable original
    else cellOwned k (g (readCell k probe))

0 sameSingleton : {0 x, y : Bool} -> Elem x [y] -> x = y
sameSingleton Here = Refl
sameSingleton (There later) impossible

0 tailEmpty : (k : Bool) -> (tail : List (Binding Bool BitValue)) ->
  Not (Elem k (bindingKeys tail)) ->
  ((x : Bool) -> Elem x (bindingKeys tail) -> Elem x [k]) -> tail = []
tailEmpty k [] absent sound = Refl
tailEmpty k (Bind x val :: rest) absent sound =
  case sameSingleton (sound x Here) of Refl => void (absent Here)

0 oneCellComplete : (k : Bool) -> (table : OwnedTable Bool BitValue (one k)) ->
  bindings (cellTable k (lookupBinding @{keyEq} k (ownedValues table))) =
  bindings (ownedValues table)
oneCellComplete k (MkOwnedTable (MkCoeffectContext [] _) _) = Refl
oneCellComplete k (MkOwnedTable (MkCoeffectContext (Bind x val :: rest)
  (UniqueCons fresh _)) sound) = case sameSingleton (sound x Here) of
    Refl => case tailEmpty k rest fresh (\y, p => sound y (There p)) of
      Refl => case k of
        False => Refl
        True => Refl

0 cellOwnedBindings : (k : Bool) -> (v : Maybe (BitValue k)) ->
  bindings (ownedValues (cellOwned k v)) = bindings (cellTable k v)
cellOwnedBindings k Nothing = Refl
cellOwnedBindings k (Just v) = Refl

0 undoOnContents : (k : Bool) -> (f, g : Maybe (BitValue k) -> Maybe (BitValue k)) ->
  ((v : Maybe (BitValue k)) -> g (f v) = v) -> (original, p : Local k) ->
  bindings (ownedValues (localTable (undoLocal k f g original p))) =
    bindings (cellTable k (g (readCell k p)))
undoOnContents k f g rec original p with (decEq @{cellEq k} (readCell k p) (f (readCell k original)))
  undoOnContents k f g rec original p | Yes same =
    trans (sym (oneCellComplete k (localTable original)))
      (cong (bindings . cellTable k) (sym (trans (cong g same) (rec (readCell k original)))))
  undoOnContents k f g rec original p | No _ = cellOwnedBindings k (g (readCell k p))

runA : DepValues Bool BitValue [False] -> Local True -> Either Void (Local True, Local True -> Local True)
runA (OneDepValue bit NoDepValues) before = Right
  (modifyLocal True (moveA bit) before, undoLocal True (moveA bit) (moveA bit) before)

runB : DepValues Bool BitValue [] -> Local False -> Either Void (Local False, Local False -> Local False)
runB NoDepValues before = Right (modifyLocal False moveB before, undoLocal False moveB undoB before)

0 rightInjective : {0 a, b : Type} -> {0 x, y : a} -> Right {a = b} x = Right y -> x = y
rightInjective Refl = Refl

0 modifyRecovery : {auto eq : DecEq Bool} -> (k : Bool) ->
  (f, g : Maybe (BitValue k) -> Maybe (BitValue k)) -> (before : Local k) ->
  undoLocal k f g before (normalizeLocal @{eq} (one k) (modifyLocal k f before)) = before
modifyRecovery @{eq} k f g before@(MkLocalState w t) =
  rewrite normalizeReadSame @{eq} k (modifyLocal k f before) in
  rewrite readLocal k w (f (readCell k before)) in
  rewrite sameCellRefl k (f (readCell k before)) in Refl

0 witnessA : {auto eq : DecEq Bool} ->
  (caps : DepValues Bool BitValue [False]) -> (before, after : Local True) ->
  (undo : Local True -> Local True) -> runA caps before = Right (after, undo) ->
  normalizeLocal @{eq} (one True) before = before ->
  undo (normalizeLocal @{eq} (one True) after) = before
witnessA (OneDepValue bit NoDepValues) before after undo ran canonical =
  case rightInjective ran of Refl => modifyRecovery @{eq} True (moveA bit) (moveA bit) before

0 witnessB : {auto eq : DecEq Bool} ->
  (caps : DepValues Bool BitValue []) -> (before, after : Local False) ->
  (undo : Local False -> Local False) -> runB caps before = Right (after, undo) ->
  normalizeLocal @{eq} (one False) before = before ->
  undo (normalizeLocal @{eq} (one False) after) = before
witnessB NoDepValues before after undo ran canonical =
  case rightInjective ran of Refl => modifyRecovery @{eq} False moveB undoB before

aStep : StepEffect Bool BitValue Unit Void [False] (one True)
aStep = MkStepEffect Nothing runA witnessA

bStep : StepEffect Bool BitValue Unit Void [] (one False)
bStep = MkStepEffect Nothing runB witnessB

aComponent : Component Bool BitValue Unit Void
aComponent = MkComponent (one False) (one True) [aStep]

bComponent : Component Bool BitValue Unit Void
bComponent = MkComponent none (one False) [bStep]

public export
BitSystem : Type
BitSystem = SystemState Nat Bool BitValue Unit Void

public export
bitStart : BitSystem
bitStart = MkSystemState () emptyContext

aView : View Nat [False]
aView = ProviderView 1 EmptyView

bReloading : Fiber Nat Bool BitValue Unit Void
bReloading = MkFiber bComponent Root False emptyOwned (Reloading [bStep] id EmptyView)

aReloading : Fiber Nat Bool BitValue Unit Void
aReloading = MkFiber aComponent Root False emptyOwned (Reloading [aStep] id aView)

bActive : Fiber Nat Bool BitValue Unit Void
bActive = MkFiber bComponent Root False (localTable (local False () (Just False)))
  (Active (pushLocalUndo @{keyEq} (one False) id
    (undoLocal False moveB undoB (MkLocalState ()
      (restrictOwnedPreservingOrder @{keyEq} (one False) emptyContext)))) EmptyView)

aActive : Fiber Nat Bool BitValue Unit Void
aActive = MkFiber aComponent Root False (localTable (local True () (Just Nothing)))
  (Active (pushLocalUndo @{keyEq} (one True) id
    (undoLocal True (moveA False) (moveA False) (MkLocalState ()
      (restrictOwnedPreservingOrder @{keyEq} (one True) emptyContext)))) aView)

0 cutA : BitSystem
cutA = MkSystemState () (insertBinding @{nameEq} 0 (freshFiber aComponent Root) emptyContext Refl)

0 twoUnique : UniqueKeys {key = Nat} [1, 0]
twoUnique = uniqueBindings (insertBinding @{nameEq} 1 (freshFiber bComponent Root) (registry cutA) Refl)

0 twoFiber : Fiber Nat Bool BitValue Unit Void -> Fiber Nat Bool BitValue Unit Void -> BitSystem
twoFiber a b = MkSystemState () (MkCoeffectContext [Bind 1 b, Bind 0 a] twoUnique)

0 cutAB, bBegun, bFinished, aBegun, aFinished : BitSystem
cutAB = twoFiber (freshFiber aComponent Root) (freshFiber bComponent Root)
bBegun = twoFiber (freshFiber aComponent Root) bReloading
bFinished = twoFiber (freshFiber aComponent Root) bActive
aBegun = twoFiber aReloading bActive
aFinished = twoFiber aActive bActive

0 bFinishedView : fiberViewInvariant @{nameEq} @{keyEq} bActive (registry bFinished) = True
bFinishedView = Refl

0 aTarget : targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq} aReloading (registry aBegun)) aView = True
aTarget = Refl

0 bFinishedWF : registryWellFormed @{nameEq} @{keyEq} bFinished = True
bFinishedWF = rewrite bFinishedView in Refl

0 bFinishRaw : applyAction @{nameEq} @{keyEq} (LAdvance 1) bBegun = Just (LFinishTag, bFinished)
bFinishRaw = rewrite readRestricted False () Nothing in Refl

0 aFinishRaw : applyAction @{nameEq} @{keyEq} (LAdvance 0) aBegun = Just (LFinishTag, aFinished)
aFinishRaw = rewrite aTarget in rewrite readRestricted True () Nothing in Refl

0 bFinishCheck : checkedApplyAction @{nameEq} @{keyEq} (LAdvance 1) bBegun = Just (LFinishTag, bFinished)
bFinishCheck = rewrite bFinishRaw in rewrite bFinishedWF in Refl

0 aFinishCheck : checkedApplyAction @{nameEq} @{keyEq} (LAdvance 0) aBegun = Just (LFinishTag, aFinished)
aFinishCheck = rewrite aFinishRaw in Refl

0 bAdvance : Transition bBegun bFinished
bAdvance = Fired nameEq keyEq (LAdvance 1) LFinishTag bFinishCheck

0 aAdvance : Transition aBegun aFinished
aAdvance = Fired nameEq keyEq (LAdvance 0) LFinishTag aFinishCheck

0 bitAInsert : Transition bitStart cutA
bitAInsert = Fired nameEq keyEq (OInsert 0 Root aComponent) OInsertTag Refl

0 bitBInsert : Transition cutA cutAB
bitBInsert = Fired nameEq keyEq (OInsert 1 Root bComponent) OInsertTag Refl

public export
0 bitTrace : Transitions bitStart aFinished
bitTrace = MoreTransitions bitAInsert $
  MoreTransitions bitBInsert $
  MoreTransitions (Fired nameEq keyEq (LBegin 1) LBeginTag Refl) $
  MoreTransitions bAdvance $
  MoreTransitions (Fired nameEq keyEq (LBegin 0) LBeginTag Refl) $
  MoreTransitions aAdvance NoTransitions

0 bStage : IteratorStage Nat Bool Unit Void BitValue 1 bitTrace
bStage = StageFromAdvance {before = bBegun} {afterState = bFinished}
  nameEq keyEq 1 LFinishTag bFinishCheck
  (OccursLater (OccursLater (OccursLater OccursHere)))
  bReloading Refl [bStep] id EmptyView Refl bStep [] SuffixHere

0 aStage : IteratorStage Nat Bool Unit Void BitValue 0 bitTrace
aStage = StageFromAdvance {before = aBegun} {afterState = aFinished}
  nameEq keyEq 0 LFinishTag aFinishCheck
  (OccursLater (OccursLater (OccursLater (OccursLater (OccursLater OccursHere)))))
  aReloading Refl [aStep] id aView Refl aStep [] SuffixHere

BitEffects : Type
BitEffects = EffectState Nat Bool BitValue Unit

probe : BitEffects
probe = MkEffectState () $ \n => case n of
  0 => cell True (Just False)
  1 => cell False False
  _ => emptyContext

origin : BitEffects
origin = MkEffectState () $ \n => case n of
  0 => cell True (Just True)
  1 => cell False False
  _ => emptyContext

0 differentPayloads :
  [Bind {value = BitValue} True (Just True)] = [Bind {value = BitValue} True (Just False)] -> Void
differentPayloads Refl impossible

0 bForward : TraceEffectTransformation Nat Bool Unit Void BitValue 1 bitTrace
bForward = TraceGenerator (IteratorForwardGenerator bStage)

movedOrigin : BitEffects
movedOrigin = setEffectTable @{nameEq} 1 (cell False True) origin

0 bMovesOrigin : runTraceEffectTransformation bForward origin = Just movedOrigin
bMovesOrigin = rewrite readRestricted False () (Just False) in Refl

0 agreementAt : Maybe BitEffects -> Type
agreementAt Nothing = Unit
agreementAt (Just moved) = IteratorOutcomeAgreement Nat Bool BitValue Unit Void keyEq
  (iteratorStageOutcome aStage moved) (iteratorStageOutcome aStage origin)

atA : AValue -> Local True
atA v = MkLocalState () (restrictOwnedPreservingOrder @{keyEq} (one True) (cellTable True v))

0 flipUndoRow : bindings (ownedValues (localTable
  (undoLocal True (moveA True) (moveA True) (atA (Just (Just True)))
    (atA (Just (Just False)))))) = [Bind True (Just True)]
flipUndoRow = trans (undoOnContents True (moveA True) (moveA True) (moveATwice True)
  (atA (Just (Just True))) (atA (Just (Just False))))
  (cong (bindings . cellTable True . moveA True) (readRestricted True () (Just (Just False))))

0 fixedUndoRow : bindings (ownedValues (localTable
  (undoLocal True (moveA False) (moveA False) (atA (Just (Just True)))
    (atA (Just (Just False)))))) = [Bind True (Just False)]
fixedUndoRow = trans (undoOnContents True (moveA False) (moveA False) (moveATwice False)
  (atA (Just (Just True))) (atA (Just (Just False))))
  (cong (bindings . cellTable True . moveA False) (readRestricted True () (Just (Just False))))

0 noMovedAgreement : agreementAt (Just movedOrigin) -> Void
noMovedAgreement (IteratorSuccessfulYieldsAgree _ agrees) = case agrees probe of
  PartialDefined exact => differentPayloads (trans (sym flipUndoRow) (trans (tablesExact exact 0) fixedUndoRow))

||| Both iterator readings succeed, but the moved origin yields an inverse
||| restoring Just True at the probe; the unmoved origin restores Just False.
public export
0 bitTraceNotIndependent :
  TraceIndependent Nat Bool Unit Void BitValue keyEq bitTrace -> Void
bitTraceNotIndependent independent = noMovedAgreement
  (replace {p = agreementAt} bMovesOrigin
    (iteratorYieldsStable independent 0 1 (\case Refl impossible) aStage bForward origin))

||| The control frame has the two Active bits needed by the Def. 45
||| projection, and can carry all the other registry controls as well.
||| No state map in the example changes any of these fields.
public export
record BitFrame (extra : Type) where
  constructor MkBitFrame
  aObserved : Bool
  bObserved : Bool
  otherControls : extra

public export
record BitGamma (extra : Type) where
  constructor MkBitGamma
  aCell : AValue
  bCell : Maybe Bool
  frame : BitFrame extra

-- At A's declared key, the seed and payloads are distinguishable, but
-- the two payload representations have the same observation. This is
-- an admissible Def. 24 equivalence (operations may expose the tag but
-- not the representation bit). B's declared key has exact equivalence.
aQuot : AValue -> Maybe Bool
aQuot Nothing = Nothing
aQuot (Just Nothing) = Just False
aQuot (Just (Just _)) = Just True

moveQuot : Maybe Bool -> Maybe Bool
moveQuot Nothing = Just False
moveQuot (Just False) = Nothing
moveQuot (Just True) = Just True

0 moveAQuot : (b : Bool) -> (value : AValue) -> aQuot (moveA b value) = moveQuot (aQuot value)
moveAQuot b Nothing = Refl
moveAQuot b (Just Nothing) = Refl
moveAQuot False (Just (Just x)) = Refl
moveAQuot True (Just (Just x)) = Refl

visible : Bool -> Maybe Bool -> Maybe Bool
visible False value = Nothing
visible True value = value

||| Def. 33 observes the presence and quotient value of each visible key;
||| Def. 45 masks non-Active owned tables, and (53) keeps the control frame.
public export
record BitSimeq {0 extra : Type} (left, right : BitGamma extra) where
  constructor MkBitSimeq
  0 aAgrees : visible (aObserved (frame left)) (aQuot (aCell left)) =
    visible (aObserved (frame right)) (aQuot (aCell right))
  0 bAgrees : visible (bObserved (frame left)) (bCell left) =
    visible (bObserved (frame right)) (bCell right)
  0 frameAgrees : frame left = frame right

0 bitSimeqRefl : {0 extra : Type} -> {0 gamma : BitGamma extra} -> BitSimeq gamma gamma
bitSimeqRefl = MkBitSimeq Refl Refl Refl

0 observeCong : {0 extra : Type} -> {0 left, right : BitGamma extra} ->
  frame left = frame right -> aQuot (aCell left) = aQuot (aCell right) ->
  bCell left = bCell right -> BitSimeq left right
observeCong {left} {right} frames a b = MkBitSimeq
  (trans (cong (visible (aObserved (frame left))) a)
    (cong (\ctl => visible (aObserved ctl) (aQuot (aCell right))) frames))
  (trans (cong (visible (bObserved (frame left))) b)
    (cong (\ctl => visible (bObserved ctl) (bCell right)) frames)) frames

public export
data BitActor = BA | BB

onA : {0 extra : Type} -> Bool -> BitGamma extra -> BitGamma extra
onA bit (MkBitGamma a b ctl) = MkBitGamma (moveA bit a) b ctl

onB : {0 extra : Type} -> (Maybe Bool -> Maybe Bool) -> BitGamma extra -> BitGamma extra
onB op (MkBitGamma a b ctl) = MkBitGamma a (op b) ctl

-- A's paper iterator is total, with a default False off its native
-- capability domain. Every native success uses the very same map. Both
-- evaluations used in the refutation lie inside the success domain.
forward : {0 extra : Type} -> BitActor -> BitGamma extra -> BitGamma extra
forward BA gamma = onA (fromMaybe False (bCell gamma)) gamma
forward BB gamma = onB moveB gamma

backward : {0 extra : Type} -> BitActor -> BitGamma extra -> BitGamma extra -> BitGamma extra
backward BA origin = onA (fromMaybe False (bCell origin))
backward BB origin = onB undoB

bitIterator : {0 extra : Type} -> BitActor -> BitGamma extra ->
  (BitGamma extra, BitGamma extra -> BitGamma extra, Maybe BitActor)
bitIterator actor gamma = (forward actor gamma, backward actor gamma, Nothing)

0 exactPaperRecovery : {0 extra : Type} -> (actor : BitActor) ->
  (gamma : BitGamma extra) ->
  fst (snd (bitIterator actor gamma)) (fst (bitIterator actor gamma)) = gamma
exactPaperRecovery BA (MkBitGamma a b ctl) = cong (\v => MkBitGamma v b ctl)
  (moveATwice (fromMaybe False b) a)
exactPaperRecovery BB (MkBitGamma a b ctl) = cong (\v => MkBitGamma a v ctl)
  (moveBRecovers b)

0 visibleMap : (mask : Bool) -> (f : Maybe Bool -> Maybe Bool) ->
  (a, b : Maybe Bool) -> visible mask a = visible mask b ->
  visible mask (f a) = visible mask (f b)
visibleMap False f a b same = Refl
visibleMap True f a b same = cong f same

0 actorARespects : {0 extra : Type} -> (leftBit, rightBit : Bool) ->
  (left, right : BitGamma extra) -> BitSimeq left right ->
  BitSimeq (onA leftBit left) (onA rightBit right)
actorARespects lb rb (MkBitGamma la lval lct) (MkBitGamma ra rval rct) agree =
  case frameAgrees agree of
    Refl => MkBitSimeq
      (trans (cong (visible (aObserved rct)) (moveAQuot lb la))
        (trans (visibleMap (aObserved rct) moveQuot (aQuot la) (aQuot ra) (aAgrees agree))
          (sym (cong (visible (aObserved rct)) (moveAQuot rb ra)))))
      (bAgrees agree) Refl

0 actorBRespects : {0 extra : Type} -> (op : Maybe Bool -> Maybe Bool) ->
  (left, right : BitGamma extra) -> BitSimeq left right ->
  BitSimeq (onB op left) (onB op right)
actorBRespects op (MkBitGamma la lb lct) (MkBitGamma ra rb rct) agree =
  case frameAgrees agree of
    Refl => MkBitSimeq (aAgrees agree)
      (visibleMap (bObserved rct) op lb rb (bAgrees agree)) Refl

0 forwardRespects : {0 extra : Type} -> (actor : BitActor) ->
  (left, right : BitGamma extra) -> BitSimeq left right ->
  BitSimeq (forward actor left) (forward actor right)
forwardRespects BA left right = actorARespects (fromMaybe False (bCell left))
  (fromMaybe False (bCell right)) left right
forwardRespects BB left right = actorBRespects moveB left right

0 backwardRespects : {0 extra : Type} -> (actor : BitActor) -> (origin : BitGamma extra) ->
  (left, right : BitGamma extra) -> BitSimeq left right ->
  BitSimeq (backward actor origin left) (backward actor origin right)
backwardRespects BA origin = actorARespects (fromMaybe False (bCell origin))
  (fromMaybe False (bCell origin))
backwardRespects BB origin = actorBRespects undoB

0 backwardOrigins : {0 extra : Type} -> (actor : BitActor) ->
  (left, right, p : BitGamma extra) ->
  BitSimeq (backward actor left p) (backward actor right p)
backwardOrigins BA left right p = actorARespects (fromMaybe False (bCell left))
  (fromMaybe False (bCell right)) p p bitSimeqRefl
backwardOrigins BB left right p = bitSimeqRefl

||| Eq. (54), including all arbitrary origins for both yielded inverses.
||| No continuation follows either terminal iteration.
public export
data BitReach : {0 extra : Type} -> BitActor -> BitActor -> Type where
  AtStart : {0 extra : Type} -> {0 actor : BitActor} -> BitReach {extra} actor actor
  ViaContinuation : {0 extra : Type} -> {0 root, current, next : BitActor} ->
    BitReach {extra} root current -> (origin : BitGamma extra) ->
    snd (snd (bitIterator current origin)) = Just next -> BitReach {extra} root next

0 bitReachOnly : {0 extra : Type} -> {0 root, reached : BitActor} ->
  BitReach {extra} root reached -> root = reached
bitReachOnly AtStart = Refl
bitReachOnly (ViaContinuation _ _ Refl) impossible

public export
data BitMonoid : (extra : Type) -> BitActor -> Type where
  BitIdentity : {0 extra : Type} -> {0 actor : BitActor} -> BitMonoid extra actor
  BitForward : {0 extra : Type} -> {0 actor : BitActor} -> BitMonoid extra actor
  BitYielded : {0 extra : Type} -> {0 actor : BitActor} -> BitGamma extra -> BitMonoid extra actor
  BitCompose : {0 extra : Type} -> {0 actor : BitActor} ->
    BitMonoid extra actor -> BitMonoid extra actor -> BitMonoid extra actor

runWord : {0 extra : Type} -> (actor : BitActor) -> BitMonoid extra actor ->
  BitGamma extra -> BitGamma extra
runWord actor BitIdentity gamma = gamma
runWord actor BitForward gamma = fst (bitIterator actor gamma)
runWord actor (BitYielded origin) gamma = fst (snd (bitIterator actor origin)) gamma
runWord actor (BitCompose after before) gamma = runWord actor after (runWord actor before gamma)

runAQuot : {0 extra : Type} -> BitMonoid extra BA -> Maybe Bool -> Maybe Bool
runAQuot BitIdentity v = v
runAQuot BitForward v = moveQuot v
runAQuot (BitYielded _) v = moveQuot v
runAQuot (BitCompose after before) v = runAQuot after (runAQuot before v)

runBCell : {0 extra : Type} -> BitMonoid extra BB -> Maybe Bool -> Maybe Bool
runBCell BitIdentity v = v
runBCell BitForward v = moveB v
runBCell (BitYielded _) v = undoB v
runBCell (BitCompose after before) v = runBCell after (runBCell before v)

0 aWordReads : {0 extra : Type} -> (f : BitMonoid extra BA) -> (s : BitGamma extra) ->
  (aQuot (aCell (runWord BA f s)) = runAQuot f (aQuot (aCell s)),
   bCell (runWord BA f s) = bCell s,
   frame (runWord BA f s) = frame s)
aWordReads BitIdentity s = (Refl, Refl, Refl)
aWordReads BitForward (MkBitGamma a b ctl) = (moveAQuot (fromMaybe False b) a, Refl, Refl)
aWordReads (BitYielded p) (MkBitGamma a b ctl) = (moveAQuot (fromMaybe False (bCell p)) a, Refl, Refl)
aWordReads (BitCompose f g) s =
  let (af, bf, cf) = aWordReads f (runWord BA g s)
      (ag, bg, cg) = aWordReads g s
  in (trans af (cong (runAQuot f) ag), trans bf bg, trans cf cg)

0 bWordReads : {0 extra : Type} -> (g : BitMonoid extra BB) -> (s : BitGamma extra) ->
  (aQuot (aCell (runWord BB g s)) = aQuot (aCell s),
   bCell (runWord BB g s) = runBCell g (bCell s),
   frame (runWord BB g s) = frame s)
bWordReads BitIdentity s = (Refl, Refl, Refl)
bWordReads BitForward (MkBitGamma a b ctl) = (Refl, Refl, Refl)
bWordReads (BitYielded p) (MkBitGamma a b ctl) = (Refl, Refl, Refl)
bWordReads (BitCompose f g) s =
  let (af, bf, cf) = bWordReads f (runWord BB g s)
      (ag, bg, cg) = bWordReads g s
  in (trans af ag, trans bf (cong (runBCell f) bg), trans cf cg)

0 bitCommutes : {0 extra : Type} -> (f : BitMonoid extra BA) -> (g : BitMonoid extra BB) ->
  (s : BitGamma extra) ->
  BitSimeq (runWord BA f (runWord BB g s)) (runWord BB g (runWord BA f s))
bitCommutes f g s =
  let (ax, bx, cx) = aWordReads f (runWord BB g s)
      (ay, by, cy) = bWordReads g (runWord BA f s)
      (a0, b0, c0) = aWordReads f s
      (a1, b1, c1) = bWordReads g s
  in observeCong (trans (trans cx c1) (sym (trans cy c0)))
      (trans (trans ax (cong (runAQuot f) a1)) (sym (trans ay a0)))
      (trans (trans bx b1) (sym (trans by (cong (runBCell g) b0))))

0 BitYieldSimeq : {0 extra : Type} -> BitActor -> BitGamma extra -> BitGamma extra -> Type
BitYieldSimeq {extra} actor left right =
  ((p : BitGamma extra) ->
    BitSimeq (fst (snd (bitIterator actor left)) p) (fst (snd (bitIterator actor right)) p),
   snd (snd (bitIterator actor left)) = snd (snd (bitIterator actor right)))

||| The complete nontrivial pair of the two-element family, with both
||| directed yield laws of Def. 60 (55), not just its reached executions.
public export
record BitDef60 (0 extra : Type) where
  constructor MkBitDef60
  0 commute : (f : BitMonoid extra BA) -> (g : BitMonoid extra BB) ->
    (gamma : BitGamma extra) ->
    BitSimeq (runWord BA f (runWord BB g gamma)) (runWord BB g (runWord BA f gamma))
  0 stableA : {0 i : BitActor} -> BitReach {extra} BA i ->
    (g : BitMonoid extra BB) -> (gamma : BitGamma extra) ->
    BitYieldSimeq i (runWord BB g gamma) gamma
  0 stableB : {0 j : BitActor} -> BitReach {extra} BB j ->
    (f : BitMonoid extra BA) -> (gamma : BitGamma extra) ->
    BitYieldSimeq j (runWord BA f gamma) gamma
  0 paperRecovery : (actor : BitActor) -> (s : BitGamma extra) ->
    backward actor s (forward actor s) = s
  0 paperForwardRespects : (actor : BitActor) -> (s, t : BitGamma extra) ->
    BitSimeq s t -> BitSimeq (forward actor s) (forward actor t)
  0 paperInverseRespects : (actor : BitActor) -> (origin, s, t : BitGamma extra) ->
    BitSimeq s t -> BitSimeq (backward actor origin s) (backward actor origin t)

0 stablePaperA : {0 extra : Type} -> {0 i : BitActor} -> BitReach {extra} BA i ->
  (g : BitMonoid extra BB) -> (gamma : BitGamma extra) ->
  BitYieldSimeq i (runWord BB g gamma) gamma
stablePaperA reachable g gamma = case bitReachOnly reachable of
  Refl => (backwardOrigins BA (runWord BB g gamma) gamma, Refl)

0 stablePaperB : {0 extra : Type} -> {0 j : BitActor} -> BitReach {extra} BB j ->
  (f : BitMonoid extra BA) -> (gamma : BitGamma extra) ->
  BitYieldSimeq j (runWord BA f gamma) gamma
stablePaperB reachable f gamma = case bitReachOnly reachable of
  Refl => (backwardOrigins BB (runWord BA f gamma) gamma, Refl)

public export
0 bitDef60 : (0 extra : Type) -> BitDef60 extra
bitDef60 extra = MkBitDef60 bitCommutes stablePaperA stablePaperB
  exactPaperRecovery forwardRespects backwardRespects

-- Compare full ordered bindings when interpreting an actual local callback.
0 forwardOnContents : (k : Bool) -> (op : Maybe (BitValue k) -> Maybe (BitValue k)) ->
  (s : Local k) -> bindings (ownedValues (localTable (modifyLocal k op s))) =
    bindings (cellTable k (op (readCell k s)))
forwardOnContents k op s = cellOwnedBindings k (op (readCell k s))

0 bitEndpointQuiet : quiet @{nameEq} @{keyEq} aFinished = True
bitEndpointQuiet = Refl

0 activeATotal : ActiveFiberProvidesAll keyEq aActive
activeATotal k has = case sameSingleton has of Refl => Refl

0 activeBTotal : ActiveFiberProvidesAll keyEq bActive
activeBTotal k has = case sameSingleton has of Refl => Refl

0 bitTraceTotal : TraceComponentsTotal nameEq keyEq bitTrace
bitTraceTotal =
  TraceComponentsTotalStep _ _ (\fiber, found, active =>
    case justInjective found of Refl => case active of Refl impossible) $
  TraceComponentsTotalStep _ _ (\fiber, found, active =>
    case justInjective found of Refl => case active of Refl impossible) $
  TraceComponentsTotalStep _ _ (\fiber, found, active =>
    case justInjective found of Refl => case active of Refl impossible) $
  TraceComponentsTotalStep _ _ (\fiber, found, active =>
    case justInjective found of Refl => activeBTotal) $
  TraceComponentsTotalStep _ _ (\fiber, found, active =>
    case justInjective found of Refl => case active of Refl impossible) $
  TraceComponentsTotalStep _ _ (\fiber, found, active =>
    case justInjective found of Refl => activeATotal) TraceComponentsTotalEnd

0 unitNoWrite : (before, after : BitEffects) -> effectAmbient after = effectAmbient before
unitNoWrite (MkEffectState () _) (MkEffectState () _) = Refl

public export
BitPrintedState : Type
BitPrintedState = PrintedState Nat Bool BitValue Unit Void

public export
BitComponent : Type
BitComponent = Component Bool BitValue Unit Void

public export
bitComponent : BitActor -> BitComponent
bitComponent BA = aComponent
bitComponent BB = bComponent

ownerOf : BitActor -> Nat
ownerOf BA = 0
ownerOf BB = 1

row : Nat -> BitPrintedState -> CoeffectContext Bool BitValue
row n state = effectTables (printedEffects state) n

nativeLocal : (k : Bool) -> Unit -> CoeffectContext Bool BitValue -> Local k
nativeLocal k w t = MkLocalState w (restrictOwnedPreservingOrder @{keyEq} (one k) t)

readRuntimeRow : (k : Bool) -> CoeffectContext Bool BitValue -> Maybe (BitValue k)
readRuntimeRow k table = readCell k (nativeLocal k () table)

-- Read each actor's native restriction, but keep both observations even
-- when the probe registry masks one or both rows in the Active projection.
bitsOf : BitPrintedState -> BitGamma ()
bitsOf state = MkBitGamma (readRuntimeRow True (row 0 state))
  (readRuntimeRow False (row 1 state)) (MkBitFrame True True ())

bitRow : BitActor -> BitGamma () -> CoeffectContext Bool BitValue
bitRow BA bits = cellTable True (aCell bits)
bitRow BB bits = cellTable False (bCell bits)

putRow : BitActor -> CoeffectContext Bool BitValue -> BitPrintedState -> BitPrintedState
putRow actor table (MkPrintedState fibers runtime) =
  MkPrintedState fibers (setEffectTable @{nameEq} (ownerOf actor) table runtime)

bitPrintedForward : BitActor -> BitPrintedState -> BitPrintedState
bitPrintedForward actor origin = putRow actor (bitRow actor (forward actor (bitsOf origin))) origin

bitPrintedUndo : BitActor -> BitPrintedState -> BitPrintedState -> BitPrintedState
bitPrintedUndo actor origin probe = putRow actor (bitRow actor (backward actor (bitsOf origin) (bitsOf probe))) probe

public export
bitPrintedStep : Nat -> BitActor -> BitPrintedState -> Maybe (PrintedYield BitPrintedState BitActor BitComponent)
bitPrintedStep _ actor origin = Just (MkPrintedYield (bitPrintedForward actor origin)
  (Just . bitPrintedUndo actor origin) Nothing Nothing)

public export
bitEquality : {a : Type} -> Equivalence a
bitEquality = EqEquivalence

public export
bitValueQuotient : (k : Bool) -> Equivalence (BitValue k)
bitValueQuotient False = bitEquality
bitValueQuotient True = MkEquivalence (\x, y => aQuot (Just x) = aQuot (Just y))
  (\_ => Refl) (\p => sym p) (\p, q => trans p q)

public export
bitPrintedSimeq : Equivalence BitPrintedState
bitPrintedSimeq = printedStateEquivalence nameEq keyEq bitValueQuotient

0 putKeepsRegistry : (actor : BitActor) -> (table : CoeffectContext Bool BitValue) ->
  (s : BitPrintedState) -> printedRegistry (putRow actor table s) = printedRegistry s
putKeepsRegistry actor table (MkPrintedState _ _) = Refl

0 putRead : (actor : BitActor) -> (table : CoeffectContext Bool BitValue) ->
  (s : BitPrintedState) -> (n : Nat) -> (same : Dec (n = ownerOf actor)) ->
  decEq @{nameEq} n (ownerOf actor) = same -> row n (putRow actor table s) =
  (case same of Yes _ => table; No _ => row n s)
putRead actor table (MkPrintedState _ _) .(ownerOf actor) (Yes Refl) observed = rewrite observed in Refl
putRead actor table (MkPrintedState _ _) n (No _) observed = rewrite observed in Refl

0 putOwn : (actor : BitActor) -> (table : CoeffectContext Bool BitValue) ->
  (s : BitPrintedState) -> row (ownerOf actor) (putRow actor table s) = table
putOwn BA table s = putRead BA table s 0 (Yes Refl) Refl
putOwn BB table s = putRead BB table s 1 (Yes Refl) Refl

0 putOther : (actor : BitActor) -> (table : CoeffectContext Bool BitValue) ->
  (s : BitPrintedState) -> (n : Nat) -> Not (n = ownerOf actor) ->
  row n (putRow actor table s) = row n s
putOther actor table s n different = observe (decEq @{nameEq} n (ownerOf actor)) Refl
  where
    0 observe : (same : Dec (n = ownerOf actor)) ->
      decEq @{nameEq} n (ownerOf actor) = same -> row n (putRow actor table s) = row n s
    observe (Yes same) _ = void (different same)
    observe no@(No _) exact = putRead actor table s n no exact

0 readCellTable : (k : Bool) -> (v : Maybe (BitValue k)) ->
  lookupBinding @{keyEq} k (cellTable k v) = v
readCellTable False Nothing = Refl
readCellTable False (Just v) = Refl
readCellTable True Nothing = Refl
readCellTable True (Just v) = Refl

0 bitsPut : (actor : BitActor) -> (updated : BitGamma ()) -> (s : BitPrintedState) ->
  bitsOf (putRow actor (bitRow actor updated) s) =
  MkBitGamma (case actor of BA => aCell updated; BB => aCell (bitsOf s))
             (case actor of BA => bCell (bitsOf s); BB => bCell updated)
             (MkBitFrame True True ())
bitsPut BA updated s =
  cong2 (\a, b => MkBitGamma a b (MkBitFrame True True ()))
    (trans (cong (readRuntimeRow True) (putOwn BA (bitRow BA updated) s))
      (readRestricted True () (aCell updated)))
    (cong (readRuntimeRow False) (putOther BA (bitRow BA updated) s 1 (\case Refl impossible)))
bitsPut BB updated s =
  cong2 (\a, b => MkBitGamma a b (MkBitFrame True True ()))
    (cong (readRuntimeRow True) (putOther BB (bitRow BB updated) s 0 (\case Refl impossible)))
    (trans (cong (readRuntimeRow False) (putOwn BB (bitRow BB updated) s))
      (readRestricted False () (bCell updated)))

0 bitsAfterForward : (actor : BitActor) -> (s : BitPrintedState) ->
  bitsOf (putRow actor (bitRow actor (forward actor (bitsOf s))) s) = forward actor (bitsOf s)
bitsAfterForward BA s = bitsPut BA (forward BA (bitsOf s)) s
bitsAfterForward BB s = bitsPut BB (forward BB (bitsOf s)) s

0 bitsAfterUndo : (actor : BitActor) -> (origin, s : BitPrintedState) ->
  bitsOf (putRow actor (bitRow actor (backward actor (bitsOf origin) (bitsOf s))) s) =
  backward actor (bitsOf origin) (bitsOf s)
bitsAfterUndo BA origin s = bitsPut BA (backward BA (bitsOf origin) (bitsOf s)) s
bitsAfterUndo BB origin s = bitsPut BB (backward BB (bitsOf origin) (bitsOf s)) s

0 bitPrintedTerminal : {0 n : Nat} -> {0 seed, current : BitActor} ->
  PrintedReach (bitPrintedStep n) seed current -> seed = current
bitPrintedTerminal PrintedRoot = Refl
bitPrintedTerminal (PrintedContinue _ _ _ Refl Refl) impossible

touched : {0 actor : BitActor} -> BitMonoid () actor -> Bool
touched BitIdentity = False
touched BitForward = True
touched (BitYielded _) = True
touched (BitCompose after before) = touched after || touched before

rowAfter : Bool -> (actor : BitActor) -> BitPrintedState -> BitGamma () -> CoeffectContext Bool BitValue
rowAfter False actor input _ = row (ownerOf actor) input
rowAfter True actor _ output = bitRow actor output

record BitRun (actor : BitActor) (word : BitMonoid () actor)
    (run : PartialMap BitPrintedState) (input : BitPrintedState) where
  constructor MkBitRun
  output : BitPrintedState
  0 runs : run input = Just output
  0 frameKept : printedRegistry output = printedRegistry input
  0 bitsRun : bitsOf output = runWord actor word (bitsOf input)
  0 ownerRow : row (ownerOf actor) output = rowAfter (touched word) actor input (bitsOf output)
  0 otherRows : (n : Nat) -> Not (n = ownerOf actor) -> row n output = row n input

0 wroteWord : (actor : BitActor) -> (word : BitMonoid () actor) -> touched word = True ->
  {0 run : PartialMap BitPrintedState} -> (s : BitPrintedState) -> (bits : BitGamma ()) ->
  run s = Just (putRow actor (bitRow actor bits) s) ->
  bitsOf (putRow actor (bitRow actor bits) s) = runWord actor word (bitsOf s) ->
  bitRow actor bits = bitRow actor (bitsOf (putRow actor (bitRow actor bits) s)) ->
  BitRun actor word run s
wroteWord actor word writes s bits exact projected contains = MkBitRun
  (putRow actor (bitRow actor bits) s) exact (putKeepsRegistry actor (bitRow actor bits) s) projected
  (rewrite writes in trans (putOwn actor (bitRow actor bits) s) contains)
  (putOther actor (bitRow actor bits) s)

-- If the second word never writes, it keeps the input's entire owned row.
0 bitsRowCong : (actor : BitActor) -> (s, out : BitPrintedState) ->
  row (ownerOf actor) s = row (ownerOf actor) out ->
  bitRow actor (bitsOf s) = bitRow actor (bitsOf out)
bitsRowCong BA s out same = cong (cellTable True . readRuntimeRow True) same
bitsRowCong BB s out same = cong (cellTable False . readRuntimeRow False) same

0 rowAfterComposeRun : (after, before : Bool) -> (actor : BitActor) ->
  (s, mid, out : BitPrintedState) ->
  row (ownerOf actor) out = rowAfter after actor mid (bitsOf out) ->
  row (ownerOf actor) mid = rowAfter before actor s (bitsOf mid) ->
  row (ownerOf actor) out = rowAfter (after || before) actor s (bitsOf out)
rowAfterComposeRun True before actor s mid out second first = second
rowAfterComposeRun False False actor s mid out second first = trans second first
rowAfterComposeRun False True actor s mid out second first =
  trans second (trans first (bitsRowCong actor mid out (sym second)))

0 bitRowAfterPut : (actor : BitActor) -> (bits : BitGamma ()) -> (s : BitPrintedState) ->
  bitRow actor bits = bitRow actor (bitsOf (putRow actor (bitRow actor bits) s))
bitRowAfterPut BA bits s = cong (bitRow BA) (sym (bitsPut BA bits s))
bitRowAfterPut BB bits s = cong (bitRow BB) (sym (bitsPut BB bits s))

0 checkedBitWord : (n : Nat) -> {0 actor : BitActor} ->
  (general : PrintedMonoid (bitPrintedStep n) actor) ->
  (word : BitMonoid () actor ** (s : BitPrintedState) ->
    BitRun actor word (runPrintedMonoid general) s)
checkedBitWord n PrintedIdentity = (BitIdentity ** \s => MkBitRun s Refl Refl Refl Refl (\_, _ => Refl))
checkedBitWord n (PrintedForward current reach) = case bitPrintedTerminal reach of
  Refl => (BitForward ** \s => wroteWord current BitForward Refl s (forward current (bitsOf s))
    Refl (bitsAfterForward current s) (bitRowAfterPut current (forward current (bitsOf s)) s))
checkedBitWord n (PrintedInverse current reach origin) = case bitPrintedTerminal reach of
  Refl => (BitYielded (bitsOf origin) ** \s => wroteWord current (BitYielded (bitsOf origin)) Refl s
    (backward current (bitsOf origin) (bitsOf s)) Refl (bitsAfterUndo current origin s)
    (bitRowAfterPut current (backward current (bitsOf origin) (bitsOf s)) s))
checkedBitWord n {actor} (PrintedCompose after before) =
  case (checkedBitWord n after, checkedBitWord n before) of
    ((f ** runF), (g ** runG)) => (BitCompose f g ** \s =>
      let prev = runG s
          next = runF (output prev)
      in MkBitRun (output next) (rewrite runs prev in runs next)
        (trans (frameKept next) (frameKept prev))
        (trans (bitsRun next) (cong (runWord actor f) (bitsRun prev)))
        (rowAfterComposeRun (touched f) (touched g) actor s (output prev) (output next)
          (ownerRow next) (ownerRow prev))
        (\other, distinct => trans (otherRows next other distinct) (otherRows prev other distinct)))

BitRowsRelated : CoeffectContext Bool BitValue -> CoeffectContext Bool BitValue -> Type
BitRowsRelated = TableRelated @{keyEq} bitValueQuotient

0 sameBitRow : (table : CoeffectContext Bool BitValue) -> BitRowsRelated table table
sameBitRow table k = maybeRelatedRefl (bitValueQuotient k) (lookupBinding @{keyEq} k table)

0 exactBitRows : (l, r : CoeffectContext Bool BitValue) -> l = r -> BitRowsRelated l r
exactBitRows l l Refl = sameBitRow l

0 quotientLift : (a, b : AValue) -> aQuot a = aQuot b ->
  MaybeRelated (BitValue True) (relation (bitValueQuotient True)) a b
quotientLift Nothing Nothing _ = BothAbsent
quotientLift Nothing (Just Nothing) eq = absurd eq
quotientLift Nothing (Just (Just _)) eq = absurd eq
quotientLift (Just Nothing) Nothing eq = absurd eq
quotientLift (Just (Just _)) Nothing eq = absurd eq
quotientLift (Just a) (Just b) exact = BothPresent exact

0 offKey : (k : Bool) -> (v : Maybe (BitValue k)) ->
  lookupBinding @{keyEq} (not k) (cellTable k v) = Nothing
offKey False Nothing = Refl
offKey False (Just _) = Refl
offKey True Nothing = Refl
offKey True (Just _) = Refl

0 actorRowsRelated : (actor : BitActor) -> (x, y : BitPrintedState) ->
  BitSimeq (bitsOf x) (bitsOf y) -> BitRowsRelated (bitRow actor (bitsOf x)) (bitRow actor (bitsOf y))
actorRowsRelated BA x y eq True =
  rewrite readCellTable True (aCell (bitsOf x)) in
  rewrite readCellTable True (aCell (bitsOf y)) in
    quotientLift (aCell (bitsOf x)) (aCell (bitsOf y)) (aAgrees eq)
actorRowsRelated BA x y eq False =
  rewrite offKey True (aCell (bitsOf x)) in rewrite offKey True (aCell (bitsOf y)) in BothAbsent
actorRowsRelated BB x y eq False =
  rewrite readCellTable False (bCell (bitsOf x)) in
  rewrite readCellTable False (bCell (bitsOf y)) in
  rewrite bAgrees eq in maybeRelatedRefl (bitValueQuotient False) (bCell (bitsOf y))
actorRowsRelated BB x y eq True =
  rewrite offKey False (bCell (bitsOf x)) in rewrite offKey False (bCell (bitsOf y)) in BothAbsent

0 pickRelated : {0 a : Type} -> {0 rel : a -> a -> Type} -> {0 x, y, f, g : Maybe a} ->
  MaybeRelated a rel x y -> MaybeRelated a rel f g ->
  MaybeRelated a rel (firstPresent x f) (firstPresent y g)
pickRelated BothAbsent next = next
pickRelated top@(BothPresent _) _ = top

0 activeRelated : {0 a : Type} -> {0 rel : a -> a -> Type} -> {0 x, y : Maybe a} ->
  (active : Bool) -> MaybeRelated a rel x y ->
  MaybeRelated a rel (activeLookup active x) (activeLookup active y)
activeRelated False _ = BothAbsent
activeRelated True agrees = agrees

0 liftRelatedRows : (k : Bool) -> (left, right : BitEffects) ->
  ((n : Nat) -> BitRowsRelated (effectTables left n) (effectTables right n)) ->
  (entries : List (Binding Nat (FiberAt Nat Bool BitValue Unit Void))) ->
  MaybeRelated (BitValue k) (relation (bitValueQuotient k))
    (printedLookup {error = Void} keyEq k left entries) (printedLookup {error = Void} keyEq k right entries)
liftRelatedRows k left right each [] = BothAbsent
liftRelatedRows k left right each (Bind n fiber :: rest) =
  pickRelated (liftRelatedRows k left right each rest)
    (activeRelated (isActive (fiberLifecycle fiber)) (each n k))

0 printedFromBitRows : (left, right : BitPrintedState) -> printedRegistry left = printedRegistry right ->
  ((n : Nat) -> BitRowsRelated (row n left) (row n right)) -> relation bitPrintedSimeq left right
printedFromBitRows (MkPrintedState reg left) (MkPrintedState other right) same each =
  replace {p = \r => relation bitPrintedSimeq (MkPrintedState reg left) (MkPrintedState r right)} same
    (MkPrintedSimeq (MkControlEquivalent (\n => fiberControlMaybeReflexive (lookupFiber @{nameEq} n reg)))
      (\k => liftRelatedRows k left right each (bindings reg)))

0 compareOwner : (writes : Bool) -> (actor : BitActor) -> (l, r, x, y : BitPrintedState) ->
  row (ownerOf actor) l = row (ownerOf actor) r ->
  row (ownerOf actor) x = rowAfter writes actor l (bitsOf x) ->
  row (ownerOf actor) y = rowAfter writes actor r (bitsOf y) ->
  BitSimeq (bitsOf x) (bitsOf y) -> BitRowsRelated (row (ownerOf actor) x) (row (ownerOf actor) y)
compareOwner False actor l r x y same ex ey _ =
  rewrite ex in rewrite ey in rewrite same in sameBitRow (row (ownerOf actor) r)
compareOwner True actor l r x y _ ex ey bits =
  rewrite ex in rewrite ey in actorRowsRelated actor x y bits

0 rowAfterForeign : (writes : Bool) -> (actor : BitActor) -> (s, mid, out : BitPrintedState) ->
  row (ownerOf actor) mid = rowAfter writes actor s (bitsOf mid) ->
  row (ownerOf actor) out = row (ownerOf actor) mid ->
  row (ownerOf actor) out = rowAfter writes actor s (bitsOf out)
rowAfterForeign False actor s mid out wrote kept = trans kept wrote
rowAfterForeign True actor s mid out wrote kept =
  trans kept (trans wrote (bitsRowCong actor mid out (sym kept)))

0 bothOrders : (f : BitMonoid () BA) -> (g : BitMonoid () BB) ->
  {lf, rg : PartialMap BitPrintedState} ->
  ((s : BitPrintedState) -> BitRun BA f lf s) -> ((s : BitPrintedState) -> BitRun BB g rg s) ->
  PartialCommute bitPrintedSimeq lf rg
bothOrders f g first second s =
  let a = first s
      b = second s
      ab = first (output b)
      ba = second (output a)
      left = trans (bitsRun ab) (cong (runWord BA f) (bitsRun b))
      right = trans (bitsRun ba) (cong (runWord BB g) (bitsRun a))
      obs = replace {p = \v => BitSimeq (bitsOf (output ab)) v} (sym right)
        (replace {p = \v => BitSimeq v (runWord BB g (runWord BA f (bitsOf s)))} (sym left)
          (commute (bitDef60 ()) f g (bitsOf s)))
  in rewrite runs a in rewrite runs b in rewrite runs ab in rewrite runs ba in
    PartialDefined (printedFromBitRows (output ab) (output ba)
      (trans (trans (frameKept ab) (frameKept b)) (sym (trans (frameKept ba) (frameKept a))))
      (\case
         0 => compareOwner (touched f) BA (output b) s (output ab) (output ba)
           (otherRows b 0 (\case Refl impossible)) (ownerRow ab)
           (rowAfterForeign (touched f) BA s (output a) (output ba)
             (ownerRow a) (otherRows ba 0 (\case Refl impossible))) obs
         1 => compareOwner (touched g) BB s (output a) (output ab) (output ba)
           (sym (otherRows a 1 (\case Refl impossible)))
           (rowAfterForeign (touched g) BB s (output b) (output ab)
             (ownerRow b) (otherRows ab 1 (\case Refl impossible))) (ownerRow ba) obs
         S (S n) => rewrite otherRows ab (S (S n)) (\case Refl impossible) in
           rewrite otherRows ba (S (S n)) (\case Refl impossible) in
           rewrite otherRows a (S (S n)) (\case Refl impossible) in
           rewrite otherRows b (S (S n)) (\case Refl impossible) in
             sameBitRow (row (S (S n)) s)))

0 comparePuts : (actor : BitActor) -> (l, r : BitGamma ()) -> (p : BitPrintedState) ->
  BitSimeq (bitsOf (putRow actor (bitRow actor l) p)) (bitsOf (putRow actor (bitRow actor r) p)) ->
  relation bitPrintedSimeq (putRow actor (bitRow actor l) p) (putRow actor (bitRow actor r) p)
comparePuts actor l r p obs = printedFromBitRows (putRow actor (bitRow actor l) p)
  (putRow actor (bitRow actor r) p)
  (trans (putKeepsRegistry actor (bitRow actor l) p) (sym (putKeepsRegistry actor (bitRow actor r) p)))
  (\n => case decEq @{nameEq} n (ownerOf actor) of
    Yes Refl => compareOwner True actor p p (putRow actor (bitRow actor l) p) (putRow actor (bitRow actor r) p) Refl
      (trans (putOwn actor (bitRow actor l) p) (bitRowAfterPut actor l p))
      (trans (putOwn actor (bitRow actor r) p) (bitRowAfterPut actor r p)) obs
    No other => exactBitRows (row n (putRow actor (bitRow actor l) p)) (row n (putRow actor (bitRow actor r) p))
      (trans (putOther actor (bitRow actor l) p n other) (sym (putOther actor (bitRow actor r) p n other))))

0 observedUndo : (actor : BitActor) -> (moved, origin : BitPrintedState) ->
  ((p : BitGamma ()) -> BitSimeq (backward actor (bitsOf moved) p) (backward actor (bitsOf origin) p)) ->
  PartialMapsEquivalent bitPrintedSimeq
    (\p => Just (putRow actor (bitRow actor (backward actor (bitsOf moved) (bitsOf p))) p))
    (\p => Just (putRow actor (bitRow actor (backward actor (bitsOf origin) (bitsOf p))) p))
observedUndo actor moved origin law p = PartialDefined
  (comparePuts actor (backward actor (bitsOf moved) (bitsOf p)) (backward actor (bitsOf origin) (bitsOf p)) p
    (replace {p = \v => BitSimeq (bitsOf (putRow actor (bitRow actor (backward actor (bitsOf moved) (bitsOf p))) p)) v}
      (sym (bitsAfterUndo actor origin p))
      (replace {p = \v => BitSimeq v (backward actor (bitsOf origin) (bitsOf p))}
        (sym (bitsAfterUndo actor moved p)) (law (bitsOf p)))))

0 yieldsFromBits : (name : Nat) -> (actor : BitActor) -> {foreign : PartialMap BitPrintedState} ->
  (origin, moved : BitPrintedState) -> foreign origin = Just moved ->
  ((p : BitGamma ()) -> BitSimeq (backward actor (bitsOf moved) p) (backward actor (bitsOf origin) p)) ->
  PrintedStable bitPrintedSimeq bitEquality (bitPrintedStep name) actor foreign origin
yieldsFromBits name actor origin moved moves law = rewrite moves in
  BothPrintedYields (observedUndo actor moved origin law) BothAbsent Refl

0 stableWithB : (n : Nat) -> (g : BitMonoid () BB) -> {foreign : PartialMap BitPrintedState} ->
  (s : BitPrintedState) -> BitRun BB g foreign s ->
  PrintedStable bitPrintedSimeq bitEquality (bitPrintedStep n) BA foreign s
stableWithB n g s run = yieldsFromBits n BA s (output run) (runs run) (\p =>
  replace {p = \o => BitSimeq (backward BA o p) (backward BA (bitsOf s) p)} (sym (bitsRun run))
    (fst (stableA (bitDef60 ()) AtStart g (bitsOf s)) p))

0 stableWithA : (n : Nat) -> (f : BitMonoid () BA) -> {foreign : PartialMap BitPrintedState} ->
  (s : BitPrintedState) -> BitRun BA f foreign s ->
  PrintedStable bitPrintedSimeq bitEquality (bitPrintedStep n) BB foreign s
stableWithA n f s run = yieldsFromBits n BB s (output run) (runs run) (\p =>
  replace {p = \o => BitSimeq (backward BB o p) (backward BB (bitsOf s) p)} (sym (bitsRun run))
    (fst (stableB (bitDef60 ()) AtStart f (bitsOf s)) p))

||| A paper seed names the literal component at a physical birth, not an
||| arbitrary later L-Advance or one of its accumulated inverses.
public export
0 BitSeedFamily : {first, last : BitSystem} -> Transitions first last -> Nat -> BitActor -> Type
BitSeedFamily trace owner actor =
  (owner = ownerOf actor, (parent : Parent Nat ** before : BitSystem ** after : BitSystem **
    edge : Transition before after **
    (OccursIn edge trace, transitionAction edge = OInsert owner parent (bitComponent actor))))

0 seedFromAction : Action Nat Bool BitValue Unit Void -> Type
seedFromAction (OInsert n _ component) = (actor : BitActor ** (n = ownerOf actor, bitComponent actor = component))
seedFromAction (ORetire _) = Unit
seedFromAction (ORemove _) = Unit
seedFromAction (LBegin _) = Unit
seedFromAction (LAdvance _) = Unit
seedFromAction (LDivert _) = Unit
seedFromAction (LLeave _) = Unit
seedFromAction (LUnload _) = Unit

data BitSeedSpine : {first, last : BitSystem} -> Transitions first last -> Type where
  BitSeedEnd : {state : BitSystem} -> BitSeedSpine (NoTransitions {state})
  BitSeedHead : {before, middle, last : BitSystem} ->
    (edge : Transition before middle) -> {rest : Transitions middle last} ->
    (0 read : seedFromAction (transitionAction edge)) -> BitSeedSpine rest ->
    BitSeedSpine (MoreTransitions edge rest)

0 bitSeeds : BitSeedSpine bitTrace
bitSeeds = BitSeedHead bitAInsert (BA ** (Refl, Refl)) $
  BitSeedHead bitBInsert (BB ** (Refl, Refl)) $
  BitSeedHead _ () $ BitSeedHead bAdvance () $
  BitSeedHead _ () $ BitSeedHead aAdvance () BitSeedEnd

0 readBitSeed : {first, last, before, after : BitSystem} -> {tape : Transitions first last} ->
  (edge : Transition before after) -> BitSeedSpine tape -> OccursIn edge tape ->
  seedFromAction (transitionAction edge)
readBitSeed edge (BitSeedHead edge read _) OccursHere = read
readBitSeed edge (BitSeedHead _ _ rest) (OccursLater later) = readBitSeed edge rest later

||| Every physical insertion has its installed seed, with the exact component.
export
0 bitSeedCoverage : {before, after : BitSystem} ->
  (edge : Transition before after) -> OccursIn edge bitTrace ->
  (owner : Nat) -> (parent : Parent Nat) -> (component : BitComponent) ->
  transitionAction edge = OInsert owner parent component ->
  (actor : BitActor ** (bitComponent actor = component, BitSeedFamily bitTrace owner actor))
bitSeedCoverage edge at owner parent component inserted =
  case replace {p = seedFromAction} inserted (readBitSeed edge bitSeeds at) of
    (actor ** (name, same)) => (actor ** (same, (name,
      (parent ** _ ** _ ** edge ** (at, trans inserted (cong (OInsert owner parent) (sym same)))))))

0 swapPartial : {0 a : Type} -> {0 eq : Equivalence a} -> {0 x, y : Maybe a} ->
  PartialRelated a (relation eq) x y -> PartialRelated a (relation eq) y x
swapPartial {eq} (PartialDefined relates) = PartialDefined (symmetric eq relates)
swapPartial PartialUndefined = PartialUndefined

0 bitPairCommute : (left, right : Nat) -> Not (left = right) ->
  (a, b : BitActor) -> BitSeedFamily bitTrace left a -> BitSeedFamily bitTrace right b ->
  (ls : PrintedMonoid (bitPrintedStep left) a) -> (rs : PrintedMonoid (bitPrintedStep right) b) ->
  PartialCommute bitPrintedSimeq (runPrintedMonoid ls) (runPrintedMonoid rs)
bitPairCommute left right diff BA BA (p, _) (q, _) _ _ = void (diff (trans p (sym q)))
bitPairCommute left right diff BB BB (p, _) (q, _) _ _ = void (diff (trans p (sym q)))
bitPairCommute left right diff BA BB _ _ ls rs =
  case (checkedBitWord left ls, checkedBitWord right rs) of
    ((f ** first), (g ** second)) => bothOrders f g first second
bitPairCommute left right diff BB BA _ _ ls rs =
  case (checkedBitWord right rs, checkedBitWord left ls) of
    ((f ** first), (g ** second)) => \s => swapPartial {eq = bitPrintedSimeq} (bothOrders f g first second s)

0 bitPairStable : (left, right : Nat) -> Not (left = right) ->
  (a, b, current : BitActor) -> BitSeedFamily bitTrace left a -> BitSeedFamily bitTrace right b ->
  (0 reach : PrintedReach (bitPrintedStep left) a current) ->
  (word : PrintedMonoid (bitPrintedStep right) b) -> (s : BitPrintedState) ->
  PrintedStable bitPrintedSimeq bitEquality (bitPrintedStep left) current (runPrintedMonoid word) s
bitPairStable left right diff BA BA _ (p, _) (q, _) _ _ _ = void (diff (trans p (sym q)))
bitPairStable left right diff BB BB _ (p, _) (q, _) _ _ _ = void (diff (trans p (sym q)))
bitPairStable left right diff BA BB current _ _ reach word s = case bitPrintedTerminal reach of
  Refl => case checkedBitWord right word of
    (g ** run) => stableWithB left g s (run s)
bitPairStable left right diff BB BA current _ _ reach word s = case bitPrintedTerminal reach of
  Refl => case checkedBitWord right word of
    (f ** run) => stableWithA left f s (run s)

||| Def. 60 in the same split-state API as the R214/R220 fixtures. The
||| certificates above transport the laws of bitDef60 for every general
||| monoid word; the registered seed family belongs to this exact tape.
export
0 bitTracePrintedIndependent : PrintedPairwise Nat BitPrintedState BitActor BitComponent
  bitPrintedSimeq bitEquality (BitSeedFamily bitTrace) bitPrintedStep
bitTracePrintedIndependent = MkPrintedPairwise bitPairCommute bitPairStable

0 canonicalBitRow : (k : Bool) -> CoeffectContext Bool BitValue -> Type
canonicalBitRow k t = bindings t = bindings (cellTable k (lookupBinding @{keyEq} k t))

0 readNativeCell : (k : Bool) -> (w : Unit) -> (t : CoeffectContext Bool BitValue) ->
  canonicalBitRow k t -> readCell k (nativeLocal k w t) = lookupBinding @{keyEq} k t
readNativeCell k w t canonical = trans
  (cong (readCell k . MkLocalState w) (canonicalNormalizationFromEqualBindings @{keyEq}
    (one k) t (cellTable k (lookupBinding @{keyEq} k t)) canonical))
  (readRestricted k w (lookupBinding @{keyEq} k t))

0 sameWrite : (actor : BitActor) -> (l, r : CoeffectContext Bool BitValue) ->
  bindings l = bindings r -> (s : BitPrintedState) ->
  EffectStateRelated keyEq (printedEffects (putRow actor l s)) (printedEffects (putRow actor r s))
sameWrite actor l r eq s = MkEffectStateRelated
  (unitNoWrite (printedEffects (putRow actor r s)) (printedEffects (putRow actor l s)))
  (\n => case decEq @{nameEq} n (ownerOf actor) of
  Yes Refl => trans (cong bindings (putOwn actor l s)) (trans eq (sym (cong bindings (putOwn actor r s))))
  No other => cong bindings (trans (putOther actor l s n other) (sym (putOther actor r s n other))))

keyOf : BitActor -> Bool
keyOf BA = True
keyOf BB = False

bitCode : (actor : BitActor) -> StepEffect Bool BitValue Unit Void
  (dependencies (componentDependencies (bitComponent actor))) (componentProvisions (bitComponent actor))
bitCode BA = aStep
bitCode BB = bStep

0 bitSeedProgram : (actor : BitActor) -> componentProgram (bitComponent actor) = [bitCode actor]
bitSeedProgram BA = Refl
bitSeedProgram BB = Refl

0 reachedBitStage : (actor : BitActor) -> IteratorStage Nat Bool Unit Void BitValue (ownerOf actor) bitTrace
reachedBitStage BA = aStage
reachedBitStage BB = bStage

||| Successful interpretation of a printed yield by the actual descriptor on
||| the tape. The native continuation is empty; the printed yield has neither
||| continuation nor registration. Even on arbitrary inverse probes we keep
||| every ordered binding, not merely its Def. 33 equivalence class.
public export
record BitNativeYield (actor : BitActor) (s : BitPrintedState) where
  constructor MkBitNativeYield
  nativeOutput : BitEffects
  nativeInverse : PartialEffectMap Nat Bool BitValue Unit
  0 nativeStageRuns : iteratorStageOutcome (reachedBitStage actor) (printedEffects s) =
    Just (IteratorYielded nativeOutput nativeInverse (MkIteratorContinuation
      {deps = dependencies (componentDependencies (bitComponent actor))}
      {provision = componentProvisions (bitComponent actor)} []))
  0 nativeForwardAgrees : EffectStateRelated keyEq nativeOutput (printedEffects (bitPrintedForward actor s))
  0 nativeInverseAgrees : (probe : BitPrintedState) -> PartialRelated BitEffects (EffectStateRelated keyEq)
    (nativeInverse (printedEffects probe)) (Just (printedEffects (bitPrintedUndo actor s probe)))

0 bNative : (s : BitPrintedState) -> BitNativeYield BB s
bNative s@(MkPrintedState fibers runtime@(MkEffectState () ts)) =
  MkBitNativeYield _ _ Refl
    (sameWrite BB _ _ (forwardOnContents False moveB (nativeLocal False () (ts 1))) s)
    readProbe
  where
    0 readProbe : (probe : BitPrintedState) -> PartialRelated BitEffects (EffectStateRelated keyEq)
      (yieldedInverseEffectMap nameEq keyEq 1 (one False)
        (undoLocal False moveB undoB (nativeLocal False () (ts 1))) (printedEffects probe))
      (Just (printedEffects (bitPrintedUndo BB s probe)))
    readProbe p@(MkPrintedState _ (MkEffectState () probeRows)) = PartialDefined
      (sameWrite BB _ _ (undoOnContents False moveB undoB moveBRecovers
        (nativeLocal False () (ts 1)) (nativeLocal False () (probeRows 1))) p)

-- B's provider row is confined to its declared key on native cuts. Off
-- that domain the paper map still has the total extension used in bitDef60.
-- No confinement hypothesis is needed on A's row or on any inverse probe.
0 aNative : (s : BitPrintedState) -> (bit : Bool) ->
  lookupBinding @{keyEq} False (row 1 s) = Just bit ->
  canonicalBitRow False (row 1 s) -> BitNativeYield BA s
aNative s@(MkPrintedState fibers runtime@(MkEffectState () ts)) bit capability confined =
  MkBitNativeYield
    (printedEffects (putRow BA (ownedValues (localTable (modifyLocal True (moveA bit)
      (nativeLocal True () (ts 0))))) s))
    (yieldedInverseEffectMap nameEq keyEq 0 (one True)
      (undoLocal True (moveA bit) (moveA bit) (nativeLocal True () (ts 0))))
    (rewrite capability in Refl)
    (rewrite observed in sameWrite BA _ _ (forwardOnContents True (moveA bit) (nativeLocal True () (ts 0))) s)
    readProbe
  where
    0 observed : bCell (bitsOf s) = Just bit
    observed = trans (readNativeCell False () (ts 1) confined) capability

    0 readProbe : (probe : BitPrintedState) -> PartialRelated BitEffects (EffectStateRelated keyEq)
      (yieldedInverseEffectMap nameEq keyEq 0 (one True)
        (undoLocal True (moveA bit) (moveA bit) (nativeLocal True () (ts 0))) (printedEffects probe))
      (Just (printedEffects (bitPrintedUndo BA s probe)))
    readProbe p@(MkPrintedState _ (MkEffectState () probeRows)) = rewrite observed in PartialDefined
      (sameWrite BA _ _ (undoOnContents True (moveA bit) (moveA bit) (moveATwice bit)
        (nativeLocal True () (ts 0)) (nativeLocal True () (probeRows 0))) p)

0 insertedA : BitSeedFamily bitTrace 0 BA
insertedA = (Refl, (Root ** _ ** _ ** bitAInsert ** (OccursHere, Refl)))

0 insertedB : BitSeedFamily bitTrace 1 BB
insertedB = (Refl, (Root ** _ ** _ ** bitBInsert ** (OccursLater OccursHere, Refl)))

0 printedOrigin : BitPrintedState
printedOrigin = MkPrintedState (registry aFinished) origin

0 printedMoved : BitPrintedState
printedMoved = MkPrintedState (registry aFinished) movedOrigin

printedBForward : PrintedMonoid (bitPrintedStep 1) BB
printedBForward = PrintedForward BB PrintedRoot

0 printedBMovesOrigin : runPrintedMonoid printedBForward printedOrigin = Just printedMoved
printedBMovesOrigin = rewrite readRestricted False () (Just False) in Refl

0 printedAgreementAt : Maybe BitPrintedState -> Type
printedAgreementAt Nothing = Unit
printedAgreementAt (Just moved) = PrintedYieldRelated BitPrintedState BitActor BitComponent
  bitPrintedSimeq bitEquality (bitPrintedStep 0 BA moved) (bitPrintedStep 0 BA printedOrigin)

0 printedStableAtRefutation : printedAgreementAt (Just printedMoved)
printedStableAtRefutation = replace {p = printedAgreementAt} printedBMovesOrigin
  (printedStable bitTracePrintedIndependent 0 1 (\case Refl impossible) BA BB BA
    insertedA insertedB PrintedRoot printedBForward printedOrigin)

||| The compared instances of (55) are exactly the successful A readings
||| of bitTraceNotIndependent. B's general forward goes to the same origin
||| as the actual native generator. The native readbacks compare both inverses
||| on *all* probes, including the one distinguishing the exact keyed rows.
public export
record BitRefutationReadback where
  constructor MkBitRefutationReadback
  0 singletonSeeds : (actor : BitActor) ->
    (componentProgram (bitComponent actor) = [bitCode actor], registrationYieldTag (bitCode actor) = Nothing)
  0 printedMove : runPrintedMonoid printedBForward printedOrigin = Just printedMoved
  0 nativeMove : runTraceEffectTransformation bForward (printedEffects printedOrigin) =
    Just (printedEffects printedMoved)
  0 nativeB : BitNativeYield BB printedOrigin
  0 nativeABefore : BitNativeYield BA printedOrigin
  0 nativeAAfter : BitNativeYield BA printedMoved
  0 yieldSimeq : printedAgreementAt (Just printedMoved)
  0 notYieldExact : Not (agreementAt (Just (printedEffects printedMoved)))

0 bitRefutationReadback : BitRefutationReadback
bitRefutationReadback = MkBitRefutationReadback
  (\actor => (bitSeedProgram actor, case actor of BA => Refl; BB => Refl))
  printedBMovesOrigin bMovesOrigin (bNative printedOrigin)
  (aNative printedOrigin False Refl Refl) (aNative printedMoved True Refl Refl)
  printedStableAtRefutation noMovedAgreement

||| Refutes the proposed Goal A bridge on one healthy, quiescent tape with
||| native ambient silence. Not a counterexample to the endpoint conclusion.
export
0 def60UnitCounterexample :
  (PrintedPairwise Nat BitPrintedState BitActor BitComponent
     bitPrintedSimeq bitEquality (BitSeedFamily bitTrace) bitPrintedStep,
   TraceNoAmbientWrites bitTrace,
   quiet @{nameEq} @{keyEq} aFinished = True,
   TraceComponentsTotal nameEq keyEq bitTrace,
   BitRefutationReadback,
   Not (TraceIndependent Nat Bool Unit Void BitValue keyEq bitTrace))
def60UnitCounterexample = (bitTracePrintedIndependent, unitTraceNoAmbientWrites,
  bitEndpointQuiet, bitTraceTotal, bitRefutationReadback, bitTraceNotIndependent)

||| Why the direct six-edge lift is unavailable: the only supplier is B,
||| and neither its insertion nor L-Begin makes its key visible to A.
||| The monoid's extra B forward at the probe in bitRefutationReadback
||| is not a second legal B iteration in this orchestration.
export
0 bitConsumerCannotOvertakeSupplier :
  (checkedApplyAction @{nameEq} @{keyEq} (LBegin 0) cutA = Nothing,
   checkedApplyAction @{nameEq} @{keyEq} (LBegin 0) cutAB = Nothing,
   checkedApplyAction @{nameEq} @{keyEq} (LBegin 0) bBegun = Nothing,
   checkedApplyAction @{nameEq} @{keyEq} (LAdvance 1) bFinished = Nothing,
   checkedApplyAction @{nameEq} @{keyEq} (LLeave 1) bFinished = Nothing)
bitConsumerCannotOvertakeSupplier = (Refl, Refl, Refl, Refl, Refl)
