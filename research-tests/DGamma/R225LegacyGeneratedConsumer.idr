module DGamma.R225LegacyGeneratedConsumer

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.R222MacroOccurrence
import DGamma.R222MacroEndpoint
import DGamma.R225LegacyLayoutProducer
import DGamma.R225LegacyMacroReplay
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| A generated child readout on the actual other trace. The indexed label
||| retains its exact child, parent and component, and the stamp comes from
||| the returned native occurrence, not a key lookup.
public export
record LegacyGeneratedImage
  (name, key, world, error : Type) (value : key -> Type) (position : Nat -> Nat)
  {initial, fromEnd, toEnd : SystemState name key value world error}
  {from : Transitions initial fromEnd} {to : Transitions initial toEnd}
  {child, parent : name} {component : Component key value world error}
  (birth : LocatedActionOccurrence (OInsert child (ChildOf parent) component) from) where
  constructor MkLegacyGeneratedImage
  returnedChildBirth : LocatedActionOccurrence (OInsert child (ChildOf parent) component) to
  0 returnedChildPosition : locatedActionOrdinal returnedChildBirth = position (locatedActionOrdinal birth)
  0 returnedChildTag : transitionTag (locatedTransition returnedChildBirth) = transitionTag (locatedTransition birth)
  0 returnedChildStamp : MkRegistrationGeneration child (position (locatedActionOrdinal birth)) =
    locatedRegistrationGeneration returnedChildBirth

||| One actual macro image, retyped to the original typed generated label.
||| Its readout retains the actual ordinal, tag and generation.
export
0 legacyGeneratedBackStep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {before, after : List name} -> {swap : AdjacentActorOrderSwap name before after} ->
  {initial, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions initial sourceLast} -> {target : Transitions initial targetLast} ->
  {left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source} ->
  {right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source} ->
  {coordinates : NameBijection Nat} ->
  (step : LegacyCursorLayoutResult name key world error value nameEq keyEq protocol swap source target left right coordinates) ->
  {child, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert child (ChildOf parent) component) target) ->
  LegacyGeneratedImage name key world error value (renameBackward coordinates) {from = target} {to = source} birth
legacyGeneratedBackStep {coordinates} step birth =
  case macroBackwardBirth identityNameBijection coordinates (macroEdgeOccurrences (cursorLegacyKernel step)) birth of
    (arrived ** (same, tag, stamp)) => MkLegacyGeneratedImage arrived
      (trans same (arrivedOrdinal (toMacroLeft (macroEdgeOccurrences (cursorLegacyKernel step)) birth))) tag stamp

||| Fold the real generated image through the certified indexed chain.
||| Ordinals and stamps refer to the actual intermediate child.
export
0 legacyGeneratedBackChain :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {before, after : List name} -> {order : CertifiedActorPermutation name before after} ->
  {initial, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions initial sourceLast} -> {target : Transitions initial targetLast} ->
  {coordinates : NameBijection Nat} ->
  (run : LegacyMacroReplay name key world error value nameEq keyEq protocol order source target coordinates) ->
  {child, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert child (ChildOf parent) component) target) ->
  LegacyGeneratedImage name key world error value (renameBackward coordinates) {from = target} {to = source} birth
legacyGeneratedBackChain (LegacyMacroDone trace) birth = MkLegacyGeneratedImage birth Refl Refl Refl
legacyGeneratedBackChain {name} {key} {world} {error} {value} {source} {target}
  (LegacyMacroNext {local} {later} {middle} step rest) {child} birth =
  prepend (legacyGeneratedBackChain rest birth)
  where
    0 prepend :
      (image : LegacyGeneratedImage name key world error value (renameBackward later) {from = target} {to = middle} birth) ->
      LegacyGeneratedImage name key world error value (renameBackward (composeNameBijection local later))
        {from = target} {to = source} birth
    prepend image = finish image (legacyGeneratedBackStep step (returnedChildBirth image))
      where
        0 finish :
          (tailImage : LegacyGeneratedImage name key world error value (renameBackward later) {from = target} {to = middle} birth) ->
          LegacyGeneratedImage name key world error value (renameBackward local) {from = middle} {to = source} (returnedChildBirth tailImage) ->
          LegacyGeneratedImage name key world error value (renameBackward (composeNameBijection local later))
            {from = target} {to = source} birth
        finish tailImage headImage = MkLegacyGeneratedImage (returnedChildBirth headImage)
          (trans (returnedChildPosition headImage) (cong (renameBackward local) (returnedChildPosition tailImage)))
          (trans (returnedChildTag headImage) (returnedChildTag tailImage))
          (trans (cong (MkRegistrationGeneration child) (cong (renameBackward local) (sym (returnedChildPosition tailImage))))
            (returnedChildStamp headImage))

||| The typed per-node origin fold reads the actual tail origin before
||| the head. Equality concerns returned occurrences, not only ordinals.
export
0 legacyMacroStepGeneratedOriginExact :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {before, between, after : List name} ->
  {swap : AdjacentActorOrderSwap name before between} -> {restOrder : CertifiedActorPermutation name between after} ->
  {initial, sourceLast, middleLast, targetLast : SystemState name key value world error} ->
  {source : Transitions initial sourceLast} -> {middle : Transitions initial middleLast} -> {target : Transitions initial targetLast} ->
  {left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source} ->
  {right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source} ->
  {local, later : NameBijection Nat} ->
  (step : LegacyCursorLayoutResult name key world error value nameEq keyEq protocol swap source middle left right local) ->
  (rest : LegacyMacroReplay name key world error value nameEq keyEq protocol restOrder middle target later) ->
  {child, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert child (ChildOf parent) component) target) ->
  returnedChildBirth (legacyGeneratedBackChain (LegacyMacroNext step rest) birth) =
    returnedChildBirth (legacyGeneratedBackStep step (returnedChildBirth (legacyGeneratedBackChain rest birth)))
legacyMacroStepGeneratedOriginExact step rest birth = Refl

||| One actual macro image, retyped to the original typed generated label.
||| Its readout retains the actual ordinal, tag and generation.
export
0 legacyGeneratedForwardStep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {before, after : List name} -> {swap : AdjacentActorOrderSwap name before after} ->
  {initial, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions initial sourceLast} -> {target : Transitions initial targetLast} ->
  {left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source} ->
  {right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source} ->
  {coordinates : NameBijection Nat} ->
  (step : LegacyCursorLayoutResult name key world error value nameEq keyEq protocol swap source target left right coordinates) ->
  {child, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert child (ChildOf parent) component) source) ->
  LegacyGeneratedImage name key world error value (renameForward coordinates) {from = source} {to = target} birth
legacyGeneratedForwardStep {coordinates} step birth =
  case macroForwardBirth identityNameBijection coordinates (macroEdgeOccurrences (cursorLegacyKernel step)) birth of
    (arrived ** (same, tag, stamp)) => MkLegacyGeneratedImage arrived
      (trans same (arrivedOrdinal (toMacroRight (macroEdgeOccurrences (cursorLegacyKernel step)) birth))) tag stamp

||| Fold the real generated image through the certified indexed chain.
||| Ordinals and stamps refer to the actual intermediate child.
export
0 legacyGeneratedForwardChain :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {before, after : List name} -> {order : CertifiedActorPermutation name before after} ->
  {initial, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions initial sourceLast} -> {target : Transitions initial targetLast} ->
  {coordinates : NameBijection Nat} ->
  (run : LegacyMacroReplay name key world error value nameEq keyEq protocol order source target coordinates) ->
  {child, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert child (ChildOf parent) component) source) ->
  LegacyGeneratedImage name key world error value (renameForward coordinates) {from = source} {to = target} birth
legacyGeneratedForwardChain (LegacyMacroDone trace) birth = MkLegacyGeneratedImage birth Refl Refl Refl
legacyGeneratedForwardChain {name} {key} {world} {error} {value} {source} {target}
  (LegacyMacroNext {local} {later} {middle} step rest) {child} birth =
  prepend (legacyGeneratedForwardStep step birth)
  where
    0 prepend :
      (image : LegacyGeneratedImage name key world error value (renameForward local) {from = source} {to = middle} birth) ->
      LegacyGeneratedImage name key world error value (renameForward (composeNameBijection local later))
        {from = source} {to = target} birth
    prepend image = finish image (legacyGeneratedForwardChain rest (returnedChildBirth image))
      where
        0 finish :
          (firstImage : LegacyGeneratedImage name key world error value (renameForward local) {from = source} {to = middle} birth) ->
          LegacyGeneratedImage name key world error value (renameForward later) {from = middle} {to = target} (returnedChildBirth firstImage) ->
          LegacyGeneratedImage name key world error value (renameForward (composeNameBijection local later))
            {from = source} {to = target} birth
        finish firstImage lastImage = MkLegacyGeneratedImage (returnedChildBirth lastImage)
          (trans (returnedChildPosition lastImage) (cong (renameForward later) (returnedChildPosition firstImage)))
          (trans (returnedChildTag lastImage) (returnedChildTag firstImage))
          (trans (cong (MkRegistrationGeneration child) (cong (renameForward later) (sym (returnedChildPosition firstImage))))
            (returnedChildStamp lastImage))

||| Preserve the dependent prefix, edge and suffix of the typed birth
||| in the original R6 input/output vocabulary.
export
0 legacyOldGeneratedFromAction :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, end : SystemState name key value world error} -> {trace : Transitions initial end} ->
  {child, parent : name} -> {component : Component key value world error} ->
  LocatedActionOccurrence (OInsert child (ChildOf parent) component) trace ->
  LocatedGeneratedRegistration child parent component trace
legacyOldGeneratedFromAction (MkLocatedActionOccurrence before after earlier edge later labelled decomposition) =
  MkLocatedGeneratedRegistration before after earlier edge later labelled decomposition

||| The actual migrating old-style consumer accepts a nominal generated
||| registration on the target and returns a nominal source origin.
export
0 legacyMacroOldGeneratedOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {before, after : List name} -> {order : CertifiedActorPermutation name before after} ->
  {initial, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions initial sourceLast} -> {target : Transitions initial targetLast} ->
  {coordinates : NameBijection Nat} ->
  (run : LegacyMacroReplay name key world error value nameEq keyEq protocol order source target coordinates) ->
  {child, parent : name} -> {component : Component key value world error} ->
  LocatedGeneratedRegistration child parent component target -> LocatedGeneratedRegistration child parent component source
legacyMacroOldGeneratedOrigin run occurrence = legacyOldGeneratedFromAction
  (returnedChildBirth (legacyGeneratedBackChain run (generatedRegistrationActionOccurrence occurrence)))

||| R6 node-origin law, migrated to the macro step carrier, on the very
||| same old nominal generated-registration argument and result types. It
||| uses the tail origin in its native state before reading the head.
export
0 legacyMacroOldStepGeneratedOriginExact :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {before, between, after : List name} ->
  {swap : AdjacentActorOrderSwap name before between} -> {restOrder : CertifiedActorPermutation name between after} ->
  {initial, sourceLast, middleLast, targetLast : SystemState name key value world error} ->
  {source : Transitions initial sourceLast} -> {middle : Transitions initial middleLast} -> {target : Transitions initial targetLast} ->
  {left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source} ->
  {right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source} ->
  {local, later : NameBijection Nat} ->
  (step : LegacyCursorLayoutResult name key world error value nameEq keyEq protocol swap source middle left right local) ->
  (rest : LegacyMacroReplay name key world error value nameEq keyEq protocol restOrder middle target later) ->
  {child, parent : name} -> {component : Component key value world error} ->
  (occurrence : LocatedGeneratedRegistration child parent component target) ->
  legacyMacroOldGeneratedOrigin (LegacyMacroNext step rest) occurrence =
    legacyOldGeneratedFromAction (returnedChildBirth (legacyGeneratedBackStep step
      (generatedRegistrationActionOccurrence (legacyMacroOldGeneratedOrigin rest occurrence))))
legacyMacroOldStepGeneratedOriginExact {child} {parent} {component} {middle} step rest occurrence =
  trans (cong legacyOldGeneratedFromAction
      (legacyMacroStepGeneratedOriginExact step rest (generatedRegistrationActionOccurrence occurrence)))
    (cong (\tailBirth => legacyOldGeneratedFromAction (returnedChildBirth (legacyGeneratedBackStep step tailBirth)))
      (sym (viewCoherent (returnedChildBirth (legacyGeneratedBackChain rest (generatedRegistrationActionOccurrence occurrence))))))
  where
    0 viewCoherent : (birth : LocatedActionOccurrence (OInsert child (ChildOf parent) component) middle) ->
      generatedRegistrationActionOccurrence (legacyOldGeneratedFromAction birth) = birth
    viewCoherent (MkLocatedActionOccurrence before after earlier edge later labelled decomposition) = Refl
