module DGamma.CP5ExactUniformSeed

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5ExactGuardLegal
import DGamma.CP5ExactLegalCuts
import DGamma.CP5ExactOwnerWords
import DGamma.CP5ExactPhysicalInventory
import DGamma.CP5ExactPhysicalPrograms
import DGamma.CP5ExactPhysicalUndo
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5ExactProjectSeed
import DGamma.CP5ExactProjectedAdvance
import DGamma.CP5ExactRetainedAccumulator
import DGamma.CP5ExactSeedEndpoint
import DGamma.CP5ExactSeedPrefix
import DGamma.CP5ExactUndoReadback
import DGamma.CP5ExactUniformNative
import DGamma.CP5ExactUniformPhysical
import DGamma.CP5GuardLegalIndependent
import DGamma.CP5GuardLegalPhysical
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R61Evaluated
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R65ActiveRow
import DGamma.Effects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Agreement of the source capture interpreter with the uniform local
||| interpreter used for new checked closing-free cuts. The source also
||| has real closing operations, which are handled by its separate
||| physical readback, not required of the closing-free interpreter.
public export
record ExactSeedCoordinates {name, key, world, error, gamma : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key} {first, last : SystemState name key value world error} {whole : Transitions first last}
  {stage : name -> Type} {effect : (actor : name) -> stage actor -> EffFn gamma}
  (model : ExactPhysicalRealization ne ke whole stage effect) (uniform : ExactUniformNative ne ke whole stage effect) where
  constructor MkExactSeedCoordinates
  0 sourceCoordinate : (state : SystemState name key value world error) -> encodePhysical model state = encodeNative uniform state
  0 sourceCursorCode : (letter : L3R61Forward whole) -> representsCursor uniform (forwardActor letter) (exactCursorCode letter) (stageAtPhysical model letter)
  0 sourceUndoRead : ExactUndoReadback model
  0 sourceUndoCoordinate : (actor : name) -> (p : CoeffectSpec key) -> (g : gamma) ->
    normalizeLocal @{ke} p (decodeUndoLocal sourceUndoRead actor p g) = normalizeLocal @{ke} p (decodeNative uniform actor p g)

0 sameSeedMeaning : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (uniform : ExactUniformNative ne ke whole stage effect) ->
  {0 left, right : name} -> {0 lcode, rcode : ExactCursorCode key value world error} -> {0 l : stage left} -> {0 r : stage right} ->
  left = right -> lcode = rcode -> representsCursor uniform left lcode l -> representsCursor uniform right rcode r ->
  ((g : gamma) -> fst (effect left l g) = fst (effect right r g),
    (origin, probe : gamma) -> snd (effect left l origin) probe = snd (effect right r origin) probe)
sameSeedMeaning uniform Refl Refl left right = cursorMeaning uniform _ _ _ _ left right

||| The one-head assumption used by physical deletion is discharged by
||| dispatching the uniform semantics at the actual checked projection.
export
0 uniformSeedModel : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> (uniform : ExactUniformNative ne ke whole stage effect) ->
  ExactSeedCoordinates model uniform -> bindings (registry first) = [] ->
  ((label : L3R61Forward whole) -> TotalNativeStep (forwardStep label)) -> ExactSeedModel model
uniformSeedModel {name} {key} {world} {error} {value} {ne} {ke} {first} {last} {whole} {stage} {effect} model uniform here empty totalStage =
  MkExactSeedModel totalStage readProjected
  where
    0 zeroRight : {a, b : SystemState name key value world error} -> (path : Transitions a b) -> appendTransitions path NoTransitions = path
    zeroRight NoTransitions = Refl
    zeroRight (MoreTransitions edge later) = cong (MoreTransitions edge) (zeroRight later)

    0 readProjected : (label : L3R61Forward whole) -> {0 cut, next : SystemState name key value world error} ->
      {0 tape : Transitions first cut} -> {0 actions : List (Action name key value world error)} ->
      (0 word : CanonicalWord ne ke actions tape) -> cursorWordSafe word = True -> NativeActionInclusion tape whole ->
      cursorSafeLabel {name} {key} {world} {error} {value} (LAdvance (forwardActor label)) (transitionTag (locatedTransition (forwardOccurrence label))) = True ->
      GuardLegalMove ne ke whole (LAdvance (forwardActor label)) (transitionTag (locatedTransition (forwardOccurrence label))) cut next ->
      GuardLiveCursor ne (forwardActor label) (forwardComponent label) (forwardView label) (forwardStep label) (forwardRest label) cut ->
      letterForward effect (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model) label)
        (encodePhysical model cut) = encodePhysical model next
    readProjected label {cut} {next} {tape} word safe include stepSafe moved live =
      case readExactSeedAdvance stepSafe moved live of
        (prior ** edge ** native) =>
          let 0 cursor = MkExactLegalAdvance (forwardView label) prior edge native Refl
                (liftExactLegalCut word safe empty include (physicalPrefixReached tape NoTransitions (zeroRight tape) (wordAligned word)))
                (forwardOccurrence label)
              0 picked = nativeAdvance uniform (forwardActor label) cursor in
          trans (cong (fst . effect (forwardActor label) (stageAtPhysical model label)) (sourceCoordinate here cut))
            (trans (fst (sameSeedMeaning uniform Refl Refl (sourceCursorCode here label) (readCode picked)) (encodeNative uniform cut))
              (trans (readAdvance picked) (sym (sourceCoordinate here next))))


||| Replay the proved literal program equality on paper Γ for the original
||| and the actual constructed seed. Probes come from the seed's legal
||| Active row, so no recovery route is fed to the closing-free interpreter.
export
0 uniformSeedActiveUndo : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> (uniform : ExactUniformNative ne ke whole stage effect) ->
  ExactSeedCoordinates model uniform -> ExactPhysicalObservation model ->
  bindings (registry first) = [] -> AlignedTransitions name key world error value ne ke whole ->
  {withdrawn : List name} -> {letters : List (L3R61Forward whole)} ->
  (seed : ExactSeedPrefix model protocol withdrawn (NoTransitions {state = last}) letters) -> SeedActiveUndo ne last (seedCut seed)
uniformSeedActiveUndo {name} {key} {world} {error} {value} {ne} {ke} {first} {last} {whole} {stage} {effect}
    model uniform coordinates obs empty aligned seed =
  case exactOriginalInventory ne ke whole empty aligned model obs (nativeLaws uniform) of
    (_ ** (original, _)) => case exactOriginalInventory ne ke (seedTracePrefix seed) empty
        (wordAligned (seedPrefixWord seed)) projected projectedObs (nativeLaws uniform) of
      (_ ** (actual, _)) => \actor, old, found, input => localStateRuntimeSymmetric
        (exactRetainedAccumulator identityNameBijection projected model (nativeLaws uniform) (nativeLaws uniform)
          forward paired (trans (uniformPhysicalEncoding uniform (seedPrefixWord seed) (seedPrefixSafe seed) empty (seedAlphabetInclusion seed) first)
            (sym (sourceCoordinate coordinates first))) empty (wordAligned (seedPrefixWord seed)) aligned
          actual original actor found old input)
  where
    0 projected : ExactPhysicalRealization ne ke (seedTracePrefix seed) stage effect
    projected = uniformPhysical uniform (seedPrefixWord seed) (seedPrefixSafe seed) empty (seedAlphabetInclusion seed)

    0 projectedObs : ExactPhysicalObservation projected
    projectedObs = uniformPhysicalObservation uniform (seedPrefixWord seed) (seedPrefixSafe seed) empty (seedAlphabetInclusion seed)

    0 zeroRight : {a, b : SystemState name key value world error} -> (path : Transitions a b) -> appendTransitions path NoTransitions = path
    zeroRight NoTransitions = Refl
    zeroRight (MoreTransitions edge later) = cong (MoreTransitions edge) (zeroRight later)

    0 projectedCode : (head : L3R61Forward (seedTracePrefix seed)) ->
      representsCursor uniform (forwardActor head) (exactCursorCode head) (stageAtPhysical projected head)
    projectedCode = uniformPhysicalRepresents uniform (seedPrefixWord seed) (seedPrefixSafe seed) empty (seedAlphabetInclusion seed)

    0 forward : ExactCursorCompatible identityNameBijection projected model
    forward seedHead sourceHead owner code = fst (sameSeedMeaning uniform owner code (projectedCode seedHead) (sourceCursorCode coordinates sourceHead))

    0 inverse : ExactUndoCursorCompatible identityNameBijection projected model
    inverse seedHead sourceHead owner code = snd (sameSeedMeaning uniform owner code (projectedCode seedHead) (sourceCursorCode coordinates sourceHead))

    0 decoder : (actor : name) -> (p : CoeffectSpec key) -> (g : gamma) ->
      normalizeLocal @{ke} p (decodeUndoLocal (uniformPhysicalUndoReadback uniform (seedPrefixWord seed) (seedPrefixSafe seed) empty
        (seedAlphabetInclusion seed)) actor p g) = normalizeLocal @{ke} p (decodeNative uniform actor p g)
    decoder actor p g = cong (normalizeLocal @{ke} p)
      (uniformPhysicalUndoDecode uniform (seedPrefixWord seed) (seedPrefixSafe seed) empty (seedAlphabetInclusion seed) actor p g)

    0 paired : ExactPairedUndo identityNameBijection projected model
    paired = MkExactPairedUndo (uniformPhysicalUndoReadback uniform (seedPrefixWord seed) (seedPrefixSafe seed) empty (seedAlphabetInclusion seed))
      (sourceUndoRead coordinates) inverse (\actor, p, g => trans (decoder actor p g) (sym (sourceUndoCoordinate coordinates actor p g)))
      (\actor, row, input => case nativeProbe uniform (liftExactLegalCut (seedPrefixWord seed) (seedPrefixSafe seed) empty (seedAlphabetInclusion seed)
        (physicalPrefixReached (seedTracePrefix seed) NoTransitions (zeroRight (seedTracePrefix seed)) (wordAligned (seedPrefixWord seed)))) actor row input of
          (probe ** good) => (probe ** trans (decoder actor (componentProvisions (activeComponent row)) probe) good))
