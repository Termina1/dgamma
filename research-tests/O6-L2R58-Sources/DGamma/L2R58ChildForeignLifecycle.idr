module DGamma.L2R58ChildForeignLifecycle

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R35LeafSuffix
import DGamma.L2R39LeafBlock
import DGamma.L2R47Route
import DGamma.L2R57ChildLife

%default total
%unbound_implicits off

||| Inspect the actual checked Child3 life for absence of later publisher
||| lifecycle edges. This does not imply either publisher's final activity.
export
0 childPairHasNoPublisherLife : {0 cut : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (life : ChildThreeLife cut) ->
  ( NoLifecycleBy 5 (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childPair life))
  , NoLifecycleBy 4 (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childPair life)) )
childPairHasNoPublisherLife life =
  ( noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 5
      (noActorInOnly fiveIsNotChild) (childPair life)
  , noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 4
      (noActorInOnly fourIsNotChild) (childPair life) )
  where
    0 fiveIsNotChild : Not (the Nat 5 = 3)
    fiveIsNotChild Refl impossible

    0 fourIsNotChild : Not (the Nat 4 = 3)
    fourIsNotChild Refl impossible
