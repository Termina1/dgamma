module DGamma.CP5ExactNativeUndo

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ExactGuardLegal
import DGamma.CP5ExactOwnerWords
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5L3R61CapturedBlock
import DGamma.CP5L3R61Evaluated
import DGamma.CP5L3R61Forward
import DGamma.Effects
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Native readback of *already yielded, total local undo functions*.
||| No iterator evaluates a capability, and no new native check is run on
||| the paper probe. Both normalizations are the ones in pushLocalUndo.
public export
record ExactNativeUndoProjection {name, key, world, error, gamma : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key}
  {first, last : SystemState name key value world error} {whole : Transitions first last}
  {stage : name -> Type} {effect : (actor : name) -> stage actor -> EffFn gamma}
  (model : ExactPhysicalRealization ne ke whole stage effect) where
  constructor MkExactNativeUndoProjection
  observeLocalUndo : (actor : name) -> (component : Component key value world error) -> gamma ->
    LocalState key value world (componentProvisions component)
  0 readNativeUndoHead : (letter : L3R61Forward whole) -> (probe : gamma) ->
    observeLocalUndo (forwardActor letter) (forwardComponent letter)
      (letterInverse effect (exactPhysicalLetter (encodePhysical model) (stageAtPhysical model) letter) probe) =
    normalizeLocal @{ke} (componentProvisions (forwardComponent letter))
      (snd (l3r61Evaluated letter) (normalizeLocal @{ke} (componentProvisions (forwardComponent letter))
        (observeLocalUndo (forwardActor letter) (forwardComponent letter) probe)))

||| Read back the entire native accumulator by applying its actual pushes
||| to the projection of a paper probe. The evidence comes from native
||| captures, not pointwise agreement of the final functions as an input.
export
0 exactCapturedUndoAt : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, start, end, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> (obs : ExactNativeUndoProjection model) ->
  {actor : name} -> {opening : Nat} -> {component : Component key value world error} ->
  {prior, undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {word : List (L3R61Forward whole)} -> L3R61CapturedBlock ne ke actor whole opening component end start prior undo word ->
  (probe : gamma) -> undo (observeLocalUndo obs actor component probe) = prior (observeLocalUndo obs actor component
    (undoExactLetters effect (map (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model)) word) probe))
exactCapturedUndoAt model obs (L3R61CapturedDone _ _ _ _ _ _ _ _) probe = Refl
exactCapturedUndoAt {stage} {effect} model obs
    (L3R61CapturedStep ne ke actor whole opening component terminal {view} {step} {rest} {priorUndo} {letters}
      located native stamp _ _ _ tail) probe =
  afterTail (MkL3R61Forward ne ke actor component view step rest located priorUndo native stamp)
    (undoExactLetters effect (map (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model)) letters) probe)
    (exactCapturedUndoAt model obs tail probe)
  where
    0 afterTail : (letter : L3R61Forward whole) -> (x : gamma) ->
      undo (observeLocalUndo obs actor component probe) =
        pushLocalUndo @{ke} (componentProvisions component) priorUndo (snd (l3r61Evaluated
          (MkL3R61Forward ne ke actor component view step rest located priorUndo native stamp)))
          (observeLocalUndo obs actor component x) ->
      undo (observeLocalUndo obs actor component probe) = priorUndo (observeLocalUndo obs actor component
        (letterInverse effect (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model)
          (MkL3R61Forward ne ke actor component view step rest located priorUndo native stamp)) x))
    afterTail _ x reads = trans reads (cong priorUndo
      (sym (readNativeUndoHead obs (MkL3R61Forward ne ke actor component view step rest located priorUndo native stamp) x)))

0 pushIgnoresInputNormalization : {key, world : Type} -> {value : key -> Type} ->
  (ke : DecEq key) -> (provision : CoeffectSpec key) ->
  (prior, head : LocalState key value world provision -> LocalState key value world provision) ->
  (x : LocalState key value world provision) ->
  pushLocalUndo @{ke} provision prior head (normalizeLocal @{ke} provision x) = pushLocalUndo @{ke} provision prior head x
pushIgnoresInputNormalization ke provision prior head x =
  cong (prior . normalizeLocal @{ke} provision . head) (normalizeLocalIdempotent @{ke} provision x)

0 capturedPreservesInputNormalization : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, start, end, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> {actor : name} -> {opening : Nat} -> {component : Component key value world error} ->
  {prior, undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {word : List (L3R61Forward whole)} -> L3R61CapturedBlock ne ke actor whole opening component end start prior undo word ->
  ((x : LocalState key value world (componentProvisions component)) -> prior (normalizeLocal @{ke} (componentProvisions component) x) = prior x) ->
  (x : LocalState key value world (componentProvisions component)) -> undo (normalizeLocal @{ke} (componentProvisions component) x) = undo x
capturedPreservesInputNormalization (L3R61CapturedDone _ _ _ _ _ _ _ _) priorLaw x = priorLaw x
capturedPreservesInputNormalization
    (L3R61CapturedStep ne ke actor whole opening component terminal {view} {step} {rest} {priorUndo} located native stamp _ _ _ tail) _ x =
  capturedPreservesInputNormalization tail (pushIgnoresInputNormalization ke (componentProvisions component) priorUndo
    (snd (l3r61Evaluated (MkL3R61Forward ne ke actor component view step rest located priorUndo native stamp)))) x

||| At least one push makes a stored inverse insensitive to equivalent raw
||| representations of its input. The zero-letter accumulator is handled
||| separately as the actual identity, not assumed to normalize.
export
0 exactCaptureIgnoresInputNormalization : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, start, end, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> {actor : name} -> {opening : Nat} -> {component : Component key value world error} ->
  {prior, undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {head : L3R61Forward whole} -> {word : List (L3R61Forward whole)} ->
  L3R61CapturedBlock ne ke actor whole opening component end start prior undo (head :: word) ->
  (x : LocalState key value world (componentProvisions component)) -> undo (normalizeLocal @{ke} (componentProvisions component) x) = undo x
exactCaptureIgnoresInputNormalization
    (L3R61CapturedStep ne ke actor whole opening component terminal {view} {step} {rest} {priorUndo} located native stamp _ _ _ tail) x =
  capturedPreservesInputNormalization tail (pushIgnoresInputNormalization ke (componentProvisions component) priorUndo
    (snd (l3r61Evaluated (MkL3R61Forward ne ke actor component view step rest located priorUndo native stamp)))) x

||| Transfer comparison of total paper undo words to the two actual native
||| accumulators. Each raw local input has a common paper probe observing
||| the same runtime input in the two coordinates. No native replay at a
||| probe is involved: the stored local functions are already total.
export
0 exactNativeUndoAgreement :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR, startL, startR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {sl, sr : name -> Type} ->
  {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  (rho : NameBijection name) -> (ml : ExactPhysicalRealization ne ke left sl el) -> (mr : ExactPhysicalRealization ne ke right sr er) ->
  (ol : ExactNativeUndoProjection ml) -> (orR : ExactNativeUndoProjection mr) ->
  (actor : name) -> {component : Component key value world error} -> {openingL, openingR : Nat} ->
  {storedL, storedR : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {wl : List (L3R61Forward left)} -> {wr : List (L3R61Forward right)} ->
  L3R61CapturedBlock ne ke actor left openingL component finalL startL id storedL wl ->
  L3R61CapturedBlock ne ke (renameForward rho actor) right openingR component finalR startR id storedR wr ->
  length wl = length wr ->
  ((g : gamma) -> undoExactLetters el (map (exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml)) wl) g =
    undoExactLetters er (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) wr) g) ->
  ((g : gamma) -> LocalStateRuntimeRelated (observeLocalUndo ol actor component g) (observeLocalUndo orR (renameForward rho actor) component g)) ->
  ((input : LocalState key value world (componentProvisions component)) ->
    (probe : gamma ** (LocalStateRuntimeRelated input (observeLocalUndo ol actor component probe),
      LocalStateRuntimeRelated input (observeLocalUndo orR (renameForward rho actor) component probe)))) ->
  AccumulatorRelated storedL storedR
exactNativeUndoAgreement _ _ _ _ _ _ (L3R61CapturedDone _ _ _ _ _ _ _ _) (L3R61CapturedDone _ _ _ _ _ _ _ _) _ _ _ _ input =
  localStateRuntimeReflexive input
exactNativeUndoAgreement _ _ _ _ _ _ (L3R61CapturedDone _ _ _ _ _ _ _ _)
    (L3R61CapturedStep _ _ _ _ _ _ _ _ _ _ _ _ _ _) Refl _ _ _ _ impossible
exactNativeUndoAgreement _ _ _ _ _ _ (L3R61CapturedStep _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (L3R61CapturedDone _ _ _ _ _ _ _ _) Refl _ _ _ _ impossible
exactNativeUndoAgreement {ke} {storedL} {storedR} {component} {el} {er} {sl} {sr} rho ml mr ol orR actor {wl = headL :: restL} {wr = headR :: restR}
    capL capR _ paperSame coordinates embed input = case embed input of
  (probe ** (probeL, probeR)) =>
    let 0 readL = trans (sym (exactCaptureIgnoresInputNormalization capL input))
          (trans (cong storedL (localStateRuntimeNormalizationEqual ke (componentProvisions component) probeL))
            (trans (exactCaptureIgnoresInputNormalization capL (observeLocalUndo ol actor component probe)) (exactCapturedUndoAt ml ol capL probe)))
        0 readR = trans (sym (exactCaptureIgnoresInputNormalization capR input))
          (trans (cong storedR (localStateRuntimeNormalizationEqual ke (componentProvisions component) probeR))
            (trans (exactCaptureIgnoresInputNormalization capR (observeLocalUndo orR (renameForward rho actor) component probe)) (exactCapturedUndoAt mr orR capR probe))) in
      relateAt (undoExactLetters el (map (exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml)) (headL :: restL)) probe)
        (undoExactLetters er (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) (headR :: restR)) probe)
        (paperSame probe) readL readR
  where
    0 relateAt : (g, h : gamma) -> g = h -> storedL input = observeLocalUndo ol actor component g ->
      storedR input = observeLocalUndo orR (renameForward rho actor) component h -> LocalStateRuntimeRelated (storedL input) (storedR input)
    relateAt g _ Refl l r = replace {p = LocalStateRuntimeRelated (storedL input)} (sym r)
      (replace {p = \x => LocalStateRuntimeRelated x (observeLocalUndo orR (renameForward rho actor) component g)} (sym l) (coordinates g))
