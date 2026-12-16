module DGamma.CP5L3R7NoKeyStageYields

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Every reachable native stage in this host yields on EVERY origin. No
||| capability lookup can fail (the key type is empty), and no callback can
||| return an error. Read back the genuine fixed continuation and total inverse.
export
0 l3r7NoKeyStageYields :
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {actor : Nat} -> {tape : Transitions first end} ->
  (stage : IteratorStage Nat Void Unit Void (const Unit) actor tape) ->
  (continuation : IteratorContinuation Void (const Unit) Unit Void **
    ((origin : EffectState Nat Void (const Unit) Unit) ->
     (after : EffectState Nat Void (const Unit) Unit **
      inverse : PartialEffectMap Nat Void (const Unit) Unit **
      ( iteratorStageOutcome stage origin = Just (IteratorYielded after inverse continuation),
        (state : EffectState Nat Void (const Unit) Unit) ->
          (restored : EffectState Nat Void (const Unit) Unit ** inverse state = Just restored)))))
l3r7NoKeyStageYields
  (StageFromAdvance {before} {afterState} nameEq keyEq n tag checked occurs
    (MkFiber (MkComponent (MkCoeffectSpec [] distinct) provision program) parent retired table lifecycle)
    found remaining accumulator EmptyView reloading step rest reachable) =
  (MkIteratorContinuation rest **
    (\origin => observe origin (runStepEffect step NoDepValues
      (MkLocalState (effectAmbient origin) (restrictOwnedPreservingOrder @{keyEq} provision (effectTables origin n)))) Refl))
  where
    observe : (origin : EffectState Nat Void (const Unit) Unit) ->
      (observed : Either Void
        (LocalState Void (const Unit) Unit provision,
         LocalState Void (const Unit) Unit provision -> LocalState Void (const Unit) Unit provision)) ->
      runStepEffect step NoDepValues
        (MkLocalState (effectAmbient origin) (restrictOwnedPreservingOrder @{keyEq} provision (effectTables origin n))) = observed ->
      (after : EffectState Nat Void (const Unit) Unit **
        inverse : PartialEffectMap Nat Void (const Unit) Unit **
        ( iteratorStageOutcome (StageFromAdvance {before} {afterState} nameEq keyEq n tag checked occurs
            (MkFiber (MkComponent (MkCoeffectSpec [] distinct) provision program) parent retired table lifecycle)
            found remaining accumulator EmptyView reloading step rest reachable) origin =
              Just (IteratorYielded after inverse (MkIteratorContinuation rest)),
          (state : EffectState Nat Void (const Unit) Unit) ->
            (restored : EffectState Nat Void (const Unit) Unit ** inverse state = Just restored)))
    observe origin (Left failure) exact = absurd failure
    observe origin (Right (local, undo)) exact =
      (setEffectTable @{nameEq} n (ownedValues (localTable local)) (setEffectAmbient (localWorld local) origin) **
       yieldedInverseEffectMap nameEq keyEq n provision undo **
         (rewrite exact in Refl, \state =>
           (setEffectTable @{nameEq} n
             (ownedValues (localTable (undo (MkLocalState (effectAmbient state)
               (restrictOwnedPreservingOrder @{keyEq} provision (effectTables state n))))))
             (setEffectAmbient (localWorld (undo (MkLocalState (effectAmbient state)
               (restrictOwnedPreservingOrder @{keyEq} provision (effectTables state n))))) state) ** Refl)))
l3r7NoKeyStageYields
  (StageFromAdvance _ _ _ _ _ _ (MkFiber (MkComponent (MkCoeffectSpec (key :: _) _) _ _) _ _ _ _)
    _ _ _ _ _ _ _ _) = absurd key
