module DGamma.CP5L3R50OffsetAnchors

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48StampedYield
import DGamma.CP5L3R50AnchorLocalInput
import DGamma.CP5L3R50ForeignPath
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Sufficient operational capital for two particular stamped yields at
||| the same literal step and continuation. Each itinerary starts at that
||| yield's own cut, and agreement is on the two anchor observations only.
||| No field supplies the intended outcome or undo comparison.
public export
record L3R50OffsetAnchors
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key} {leftActor, rightActor : name}
  {firstL, endL, firstR, endR : SystemState name key value world error}
  {tapeL : Transitions firstL endL} {tapeR : Transitions firstR endR}
  {component : Component key value world error}
  {viewL, viewR : View name (dependencies (componentDependencies component))}
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)}
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))}
  {stampL, stampR : RegistrationGeneration name}
  (0 yieldedL : L3R48StampedYield nameEq keyEq leftActor tapeL component viewL step rest stampL)
  (0 yieldedR : L3R48StampedYield nameEq keyEq rightActor tapeR component viewR step rest stampR) where
  constructor MkL3R50OffsetAnchors
  leftAnchor : EffectState name key value world
  rightAnchor : EffectState name key value world
  0 leftPath : L3R50ForeignPath tapeL leftActor
    (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence (stampedYield yieldedL)))) leftAnchor
  0 rightPath : L3R50ForeignPath tapeR rightActor
    (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence (stampedYield yieldedR)))) rightAnchor
  0 sameCapability : resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) viewL leftAnchor =
    resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) viewR rightAnchor
  0 sameLocalInput : l3r50AnchorLocalInput keyEq (componentProvisions component) leftActor leftAnchor =
    l3r50AnchorLocalInput keyEq (componentProvisions component) rightActor rightAnchor
