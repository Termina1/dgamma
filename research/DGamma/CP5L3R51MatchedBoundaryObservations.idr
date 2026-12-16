module DGamma.CP5L3R51MatchedBoundaryObservations

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48OpeningGeneration
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R48OriginalYieldAtOffset
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StampedYield
import DGamma.CP5L3R50AnchorLocalInput
import DGamma.CP5L3R51OriginalSpan
import DGamma.CP5L3R51OriginalSpanAtOffset
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Sufficient residual at the two computed previous own cuts. This asks
||| for neither an itinerary nor any relation of full system or effect states.
public export
record L3R51MatchedBoundaryObservations
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, endL, endR : SystemState name key value world error}
  {tapeL : Transitions initial endL} {tapeR : Transitions initial endR}
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} {actor : name}
  {component : Component key value world error} {parentL : Parent name} {bitL : Bool}
  {tableL : OwnedTable key value (componentProvisions component)}
  {undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)}
  {viewL : View name (dependencies (componentDependencies component))}
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)}
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))}
  {offset : Nat}
  (0 pair : L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL)
  (0 position : L3R48ProgramOffset (componentProgram component) offset step rest) where
  constructor MkL3R51MatchedBoundaryObservations
  0 sameBoundaryCapability : resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) viewL
    (projectEffectState @{nameEq} (originalAnchor (l3r51OriginalSpanAtOffset (leftOriginalUndo pair) position))) =
    resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) (peerUndoView pair)
      (projectEffectState @{nameEq} (originalAnchor (l3r51OriginalSpanAtOffset (rightOriginalUndo pair) position)))
  0 sameBoundaryLocalInput : l3r50AnchorLocalInput keyEq (componentProvisions component) actor
    (projectEffectState @{nameEq} (originalAnchor (l3r51OriginalSpanAtOffset (leftOriginalUndo pair) position))) =
    l3r50AnchorLocalInput keyEq (componentProvisions component) (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
      (projectEffectState @{nameEq} (originalAnchor (l3r51OriginalSpanAtOffset (rightOriginalUndo pair) position)))
