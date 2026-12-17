module DGamma.CP5L3R58SpineReady

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R48UndoSpine
import DGamma.CP5L3R56ForeignPath
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| One nonempty spine head after physical frames. Keep the actual prefix
||| split and the real post-yield spine at the pushed accumulator index.
public export
record L3R58SpineReady
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key) (actor : name)
  {first, last : SystemState name key value world error}
  (whole : Transitions first last)
  (component : Component key value world error)
  (view : View name (dependencies (componentDependencies component)))
  (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)))
  (startUndo, endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component))
  (isolated : EffectState name key value world) where
  constructor MkL3R58SpineReady
  0 readyBefore : SystemState name key value world error
  0 readyAfter : SystemState name key value world error
  0 readyPrefix : Transitions first readyBefore
  0 readyEdge : Transition readyBefore readyAfter
  0 readyTail : Transitions readyAfter last
  0 readySplit : appendTransitions readyPrefix (MoreTransitions readyEdge readyTail) = whole
  0 readyNative : L3R48NativeYield nameEq keyEq actor readyEdge component view step rest startUndo
  0 readyRemainder : L3R48UndoSpine nameEq keyEq actor component view readyTail rest
    (pushLocalUndo @{keyEq} (componentProvisions component) startUndo (stageInverse (nativeEvaluation readyNative))) endUndo
  0 readyPath : L3R56ForeignPath keyEq actor whole isolated (projectEffectState @{nameEq} readyBefore)
