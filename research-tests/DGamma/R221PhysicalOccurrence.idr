module DGamma.R221PhysicalOccurrence

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5RetirementHistorySpike
import Data.Fin
import Data.Nat

%default total
%unbound_implicits off

||| Turn the physical coordinate of an actual occurrence into a bounded slot.
||| The bound comes from a successful read on the very same trace.
export
0 r221OccurrenceFin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  {action : Action name key value world error} ->
  (trace : Transitions first last) ->
  (occurrence : LocatedActionOccurrence action trace) ->
  (slot : Fin (transitionCount trace) ** finToNat slot = locatedActionOrdinal occurrence)
r221OccurrenceFin {name} {key} {world} {error} {value} {action} trace occurrence =
  boundToSlot (locatedActionOrdinal occurrence)
    (observedActionPositionBound name key world error value trace (locatedActionOrdinal occurrence) action
      (rawClosingActionAtLocated name key world error value trace action occurrence))
  where
    0 boundToSlot : {bound : Nat} -> (point : Nat) -> (0 fit : LT point bound) ->
      (slot : Fin bound ** finToNat slot = point)
    boundToSlot Z (LTESucc under) = (FZ ** Refl)
    boundToSlot (S point) (LTESucc under) = case boundToSlot point under of
      (slot ** exact) => (FS slot ** cong S exact)

||| A position on one physical trace has one action/tag pair. Read that pair
||| on the native spine using each occurrence's own prefix decomposition.
export
0 r221SameSlotPayload :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) ->
  {left, right : Action name key value world error} ->
  (source : LocatedActionOccurrence left trace) ->
  (other : LocatedActionOccurrence right trace) ->
  locatedActionOrdinal source = locatedActionOrdinal other ->
  (left, transitionTag (locatedTransition source)) =
  (right, transitionTag (locatedTransition other))
r221SameSlotPayload {name} {key} {world} {error} {value} trace {left} {right} source other same =
  justInjective (trans (sym (atOccurrence left source))
    (trans (cong (\point => observe point trace) same) (atOccurrence right other)))
  where
    0 observe : {a, b : SystemState name key value world error} ->
      Nat -> Transitions a b -> Maybe (Action name key value world error, RuleTag)
    observe _ NoTransitions = Nothing
    observe Z (MoreTransitions step rest) = Just (transitionAction step, transitionTag step)
    observe (S point) (MoreTransitions _ rest) = observe point rest

    0 atSplit : {a, b, c, d : SystemState name key value world error} ->
      (prior : Transitions a b) -> (step : Transition b c) -> (rest : Transitions c d) ->
      observe (transitionCount prior) (appendTransitions prior (MoreTransitions step rest)) =
      Just (transitionAction step, transitionTag step)
    atSplit NoTransitions step rest = Refl
    atSplit (MoreTransitions _ tail) step rest = atSplit tail step rest

    0 atOccurrence : (action : Action name key value world error) ->
      (hit : LocatedActionOccurrence action trace) ->
      observe (locatedActionOrdinal hit) trace = Just (action, transitionTag (locatedTransition hit))
    atOccurrence action hit =
      trans (cong (observe (locatedActionOrdinal hit)) (sym (actionOccurrenceDecomposition hit)))
        (trans (atSplit (beforeActionOccurrence hit) (locatedTransition hit) (afterActionOccurrence hit))
          (cong (\label => Just (label, transitionTag (locatedTransition hit))) (locatedAction hit)))

||| Transport only the label index. The checked transition and its physical
||| prefix are unchanged; preserve their observed coordinate and rule tag.
export
0 r221RelabelLocation :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) ->
  {actual, wanted : Action name key value world error} ->
  (hit : LocatedActionOccurrence actual trace) -> actual = wanted ->
  (same : LocatedActionOccurrence wanted trace **
    (locatedActionOrdinal same = locatedActionOrdinal hit,
     transitionTag (locatedTransition same) = transitionTag (locatedTransition hit)))
r221RelabelLocation trace hit Refl = (hit ** (Refl, Refl))

||| Change only the finite bound along a proved count equality; the observed
||| ordinal is invariant. No transition or context index is changed.
export
0 r221FinAtCount : {from, to : Nat} -> from = to -> (point : Fin from) ->
  (transported : Fin to ** finToNat transported = finToNat point)
r221FinAtCount Refl point = (point ** Refl)

||| The observation interface already furnished by the R220 physical pairing;
||| this is a cell type, not a purported independent producer of that pair.
public export
0 R221PhysicalCell :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, leftEnd, rightEnd : SystemState name key value world error} ->
  Transitions first leftEnd -> Transitions first rightEnd ->
  (Action name key value world error -> Action name key value world error) ->
  NameBijection Nat -> Nat -> Type
R221PhysicalCell {name} {key} {world} {error} {value} ab ba rename positions coordinate =
  (left : Action name key value world error **
   right : Action name key value world error **
   source : LocatedActionOccurrence left ab **
   target : LocatedActionOccurrence right ba **
   (locatedActionOrdinal source = coordinate,
    locatedActionOrdinal target = renameForward positions coordinate,
    renameBackward positions (locatedActionOrdinal target) = locatedActionOrdinal source,
    rename left = right, rename right = left,
    transitionTag (locatedTransition source) = transitionTag (locatedTransition target)))

||| Consume any certified pairing at the physical coordinate of an opaque
||| source occurrence. Tag and label identification comes from its own spine.
export
0 r221TransportForward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, leftEnd, rightEnd : SystemState name key value world error} ->
  {size : Nat} -> (ab : Transitions first leftEnd) -> (ba : Transitions first rightEnd) ->
  (rename : Action name key value world error -> Action name key value world error) ->
  (positions : NameBijection Nat) -> transitionCount ab = size ->
  ((slot : Fin size) -> R221PhysicalCell ab ba rename positions (finToNat slot)) ->
  {action : Action name key value world error} -> (source : LocatedActionOccurrence action ab) ->
  (target : LocatedActionOccurrence (rename action) ba **
    (locatedActionOrdinal target = renameForward positions (locatedActionOrdinal source),
     transitionTag (locatedTransition target) = transitionTag (locatedTransition source)))
r221TransportForward ab ba rename positions count select source = case r221OccurrenceFin ab source of
  (physical ** atPhysical) => case r221FinAtCount count physical of
    (slot ** sameIndex) => case select slot of
      (left ** right ** representative ** moved ** (atSource, atTarget, _, actionForward, _, tags)) =>
        case r221SameSlotPayload ab source representative (sym (trans atSource (trans sameIndex atPhysical))) of
          payload => case r221RelabelLocation ba moved
            (sym (trans (cong (rename . fst) payload) actionForward)) of
            (target ** (sameOrdinal, sameTag)) =>
              (target ** (trans sameOrdinal (trans atTarget (cong (renameForward positions) (trans sameIndex atPhysical))),
                trans sameTag (trans (sym tags) (sym (cong snd payload)))))

||| The reverse query uses the paired producer's actual inverse cell, and
||| identifies the supplied target by coordinate on the native target spine.
export
0 r221TransportBackward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, leftEnd, rightEnd : SystemState name key value world error} ->
  {size : Nat} -> (ab : Transitions first leftEnd) -> (ba : Transitions first rightEnd) ->
  (rename : Action name key value world error -> Action name key value world error) ->
  (positions : NameBijection Nat) -> transitionCount ba = size ->
  ((slot : Fin size) ->
    (R221PhysicalCell ab ba rename positions (renameBackward positions (finToNat slot)),
     renameForward positions (renameBackward positions (finToNat slot)) = finToNat slot)) ->
  {action : Action name key value world error} -> (target : LocatedActionOccurrence action ba) ->
  (source : LocatedActionOccurrence (rename action) ab **
    (locatedActionOrdinal source = renameBackward positions (locatedActionOrdinal target),
     transitionTag (locatedTransition source) = transitionTag (locatedTransition target)))
r221TransportBackward ab ba rename positions count select target = case r221OccurrenceFin ba target of
  (physical ** atPhysical) => case r221FinAtCount count physical of
    (slot ** sameIndex) => case select slot of
      ((left ** right ** origin ** representative ** (atSource, atTarget, _, _, actionBackward, tags)), returns) =>
        case r221SameSlotPayload ba target representative
          (sym (trans atTarget (trans returns (trans sameIndex atPhysical)))) of
          payload => case r221RelabelLocation ab origin
            (sym (trans (cong (rename . fst) payload) actionBackward)) of
            (source ** (sameOrdinal, sameTag)) =>
              (source ** (trans sameOrdinal (trans atSource (cong (renameBackward positions) (trans sameIndex atPhysical))),
                trans sameTag (trans tags (sym (cong snd payload)))))

||| Reuse the already checked inverse-origin lookup for a forward query.
||| The image comes from a finite coordinate law, with no birth selector.
export
0 r221ForwardFromInverse :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, leftEnd, rightEnd : SystemState name key value world error} ->
  {size : Nat} -> (ab : Transitions first leftEnd) -> (ba : Transitions first rightEnd) ->
  (rename : Action name key value world error -> Action name key value world error) ->
  (positions : NameBijection Nat) ->
  ((slot : Fin size) -> (moved : Fin size ** finToNat moved = renameForward positions (finToNat slot))) ->
  ((slot : Fin size) ->
    (R221PhysicalCell ab ba rename positions (renameBackward positions (finToNat slot)),
     renameForward positions (renameBackward positions (finToNat slot)) = finToNat slot)) ->
  (slot : Fin size) -> R221PhysicalCell ab ba rename positions (finToNat slot)
r221ForwardFromInverse ab ba rename positions image select slot = case image slot of
  (moved ** movedAt) =>
    replace {p = R221PhysicalCell ab ba rename positions}
      (trans (cong (renameBackward positions) movedAt) (renameLeftInverse positions (finToNat slot)))
      (fst (select moved))

||| The first two slots are fixed and the two eight-cell bands are swapped.
||| This structural Fin operation knows nothing about either trace or births.
export
0 r221SwapBands : (slot : Fin 18) ->
  (moved : Fin 18 **
    Either (finToNat moved = finToNat slot, LT (finToNat slot) 2)
      (offset : Fin 8 **
        Either (finToNat slot = 2 + finToNat offset, finToNat moved = 10 + finToNat offset)
               (finToNat slot = 10 + finToNat offset, finToNat moved = 2 + finToNat offset)))
r221SwapBands FZ = (FZ ** Left (Refl, LTESucc LTEZero))
r221SwapBands (FS FZ) = (FS FZ ** Left (Refl, LTESucc (LTESucc LTEZero)))
r221SwapBands (FS (FS index)) = case splitHalf {left = 8} {right = 8} index of
  Left (offset ** inFirst) => case addOffset 10 offset of
    (moved ** movedAt) => (moved ** Right (offset ** Left (cong (S . S) (sym inFirst), movedAt)))
  Right (offset ** inSecond) => case extend 8 offset of
    (moved ** movedAt) => (FS (FS moved) ** Right (offset ** Right (cong (S . S) (sym inSecond), cong (S . S) movedAt)))
  where
    0 splitHalf : {left, right : Nat} -> (index : Fin (left + right)) ->
      Either (low : Fin left ** finToNat low = finToNat index)
             (high : Fin right ** left + finToNat high = finToNat index)
    splitHalf {left = Z} index = Right (index ** Refl)
    splitHalf {left = S _} FZ = Left (FZ ** Refl)
    splitHalf {left = S left} (FS index) = case splitHalf {left} index of
      Left (low ** atLow) => Left (FS low ** cong S atLow)
      Right (high ** atHigh) => Right (high ** cong S atHigh)

    0 addOffset : {width : Nat} -> (start : Nat) -> (index : Fin width) ->
      (moved : Fin (start + width) ** finToNat moved = start + finToNat index)
    addOffset Z index = (index ** Refl)
    addOffset (S start) index = case addOffset start index of
      (moved ** atMoved) => (FS moved ** cong S atMoved)

    0 extend : {width : Nat} -> (extra : Nat) -> (index : Fin width) ->
      (moved : Fin (width + extra) ** finToNat moved = finToNat index)
    extend extra FZ = (FZ ** Refl)
    extend extra (FS index) = case extend extra index of
      (moved ** atMoved) => (FS moved ** cong S atMoved)

||| Name transport acts on a parent pointer only, never on a component.
public export
r221MappedParent : (Nat -> Nat) -> Parent Nat -> Parent Nat
r221MappedParent move Root = Root
r221MappedParent move (ChildOf p) = ChildOf (move p)

||| Invert a successful scalar action read into the exact dependent occurrence
||| on that very trace. This is a one-slot source read, not a population test.
export
0 r221LocateRead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) -> (point : Nat) -> (action : Action name key value world error) ->
  rawClosingActionAt name key world error value point trace = Just action ->
  (hit : LocatedActionOccurrence action trace ** locatedActionOrdinal hit = point)
r221LocateRead NoTransitions point action observed = case observed of Refl impossible
r221LocateRead (MoreTransitions (Fired nameEq keyEq label tag checked) rest) Z action observed =
  (MkLocatedActionOccurrence _ _ NoTransitions (Fired nameEq keyEq label tag checked) rest
    (justInjective observed) Refl ** Refl)
r221LocateRead (MoreTransitions step rest) (S point) action observed =
  case r221LocateRead rest point action observed of
    (MkLocatedActionOccurrence before after front stepAt back actionAt traceAt ** ordinal) =>
      (MkLocatedActionOccurrence before after (MoreTransitions step front) stepAt back actionAt
        (cong (MoreTransitions step) traceAt) ** cong S ordinal)
