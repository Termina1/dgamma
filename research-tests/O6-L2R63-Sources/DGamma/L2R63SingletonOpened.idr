module DGamma.L2R63SingletonOpened

import Data.List
import DGamma.Coeffects
import DGamma.Calculus

%default total
%unbound_implicits off

||| Native Begin payload for one ordinary StepEffect. Its captured view can
||| have arbitrary dependencies and comes from the actual old Begin below.
public export
singletonOpened : {name, key, world, error : Type} -> {value : key -> Type} ->
  (component : Component key value world error) -> (parent : Parent name) ->
  View name (dependencies (componentDependencies component)) -> Fiber name key value world error
singletonOpened component parent view = setFiberLifecycle (freshFiber component parent)
  (Reloading (componentProgram component) id view)
