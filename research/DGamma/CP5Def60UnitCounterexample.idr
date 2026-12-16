module DGamma.CP5Def60UnitCounterexample

import DGamma.Core
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.Unified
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

public export
0 bitTrace : Transitions bitStart aFinished
bitTrace = MoreTransitions (Fired nameEq keyEq (OInsert 0 Root aComponent) OInsertTag Refl) $
  MoreTransitions (Fired nameEq keyEq (OInsert 1 Root bComponent) OInsertTag Refl) $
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

-- Link the paper maps to the native callbacks. For each of the two owned
-- tables, check full ordered bindings, not only the quotient readback.
-- Foreign tables are framed by the native iterator evaluator.
0 forwardOnContents : (k : Bool) -> (op : Maybe (BitValue k) -> Maybe (BitValue k)) ->
  (s : Local k) -> bindings (ownedValues (localTable (modifyLocal k op s))) =
    bindings (cellTable k (op (readCell k s)))
forwardOnContents k op s = cellOwnedBindings k (op (readCell k s))

fromCell : (k : Bool) -> Maybe (BitValue k) -> Local k
fromCell k value = MkLocalState () (restrictOwnedPreservingOrder @{keyEq} (one k) (cellTable k value))

0 aCallbackReadback : {0 extra : Type} ->
  (a : AValue) -> (b : Bool) -> (p : BitGamma extra) -> (ctl : BitFrame extra) ->
  let input = MkBitGamma a (Just b) ctl
      (next, undo, _) = bitIterator BA input
  in ( (after : Local True ** (inverse : (Local True -> Local True) **
         (runStepEffect aStep (OneDepValue b NoDepValues) (fromCell True a) = Right (after, inverse),
          bindings (ownedValues (localTable after)) = bindings (cellTable True (aCell next)),
          bindings (ownedValues (localTable (inverse (fromCell True (aCell p))))) =
            bindings (cellTable True (aCell (undo p)))))))
aCallbackReadback a b (MkBitGamma pa pb pct) ctl =
  (modifyLocal True (moveA b) (fromCell True a) **
    (undoLocal True (moveA b) (moveA b) (fromCell True a) **
      (Refl,
       trans (forwardOnContents True (moveA b) (fromCell True a))
         (cong (bindings . cellTable True . moveA b) (readRestricted True () a)),
       trans (undoOnContents True (moveA b) (moveA b) (moveATwice b)
          (fromCell True a) (fromCell True pa))
         (cong (bindings . cellTable True . moveA b) (readRestricted True () pa)))))

0 bCallbackReadback : {0 extra : Type} ->
  (b : Maybe Bool) -> (a : AValue) -> (p : BitGamma extra) -> (ctl : BitFrame extra) ->
  let input = MkBitGamma a b ctl
      (next, undo, _) = bitIterator BB input
  in ( (after : Local False ** (inverse : (Local False -> Local False) **
         (runStepEffect bStep NoDepValues (fromCell False b) = Right (after, inverse),
          bindings (ownedValues (localTable after)) = bindings (cellTable False (bCell next)),
          bindings (ownedValues (localTable (inverse (fromCell False (bCell p))))) =
            bindings (cellTable False (bCell (undo p)))))))
bCallbackReadback b a (MkBitGamma pa pb pct) ctl =
  (modifyLocal False moveB (fromCell False b) **
    (undoLocal False moveB undoB (fromCell False b) **
      (Refl,
       trans (forwardOnContents False moveB (fromCell False b))
         (cong (bindings . cellTable False . moveB) (readRestricted False () b)),
       trans (undoOnContents False moveB undoB moveBRecovers
          (fromCell False b) (fromCell False pb))
         (cong (bindings . cellTable False . undoB) (readRestricted False () pb)))))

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

||| A refutation of the proposed bridge, not of its target confluence theorem.
||| Both Def. 60 obligations hold, the host has no varying ambient datum,
||| and the actual healthy, quiescent tape lacks native yield stability.
public export
0 def60UnitCounterexample :
  (BitDef60 (),
   quiet @{nameEq} @{keyEq} aFinished = True,
   TraceComponentsTotal nameEq keyEq bitTrace,
   (before, after : BitEffects) -> effectAmbient after = effectAmbient before,
   Not (TraceIndependent Nat Bool Unit Void BitValue keyEq bitTrace))
def60UnitCounterexample = (bitDef60 (), bitEndpointQuiet, bitTraceTotal, unitNoWrite,
  bitTraceNotIndependent)
