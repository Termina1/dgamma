module DGamma.CP5L3R7NoKeyForwardTotal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Successful native Table-1 rules have total forward effect maps on the
||| Void-key, Unit-world, Void-error host, even on arbitrary origins. Native
||| success authenticates the reloading and unloading source observations.
export
0 l3r7NoKeyForwardTotal :
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  (edge : Transition first end) -> (origin : EffectState Nat Void (const Unit) Unit) ->
  (after : EffectState Nat Void (const Unit) Unit ** partialEffectMap edge origin = Just after)
l3r7NoKeyForwardTotal {first} {end} (Fired nameEq keyEq action tag checked) origin =
  readAction action tag (checkedActionProjects nameEq keyEq action first end tag checked)
  where
    0 advanceAt : (actor : Nat) -> (observedTag : RuleTag) ->
      applyAction @{nameEq} @{keyEq} (LAdvance actor) first = Just (observedTag, end) ->
      (after : EffectState Nat Void (const Unit) Unit ** advanceRuntimeEffectMap nameEq keyEq actor first origin = Just after)
    advanceAt actor observedTag fires = readPlayer (lookupFiber @{nameEq} actor (registry first)) Refl
      where
        0 readFiber : (fiber : Fiber Nat Void (const Unit) Unit Void) ->
          lookupFiber @{nameEq} actor (registry first) = Just fiber ->
          (after : EffectState Nat Void (const Unit) Unit ** advanceRuntimeEffectMap nameEq keyEq actor first origin = Just after)
        readFiber (MkFiber component parent retired table (Inactive outcome)) found =
          void (nothingIsNotJust (trans (sym (rewrite found in Refl)) fires))
        readFiber (MkFiber component parent retired table (Active accumulator view)) found =
          void (nothingIsNotJust (trans (sym (rewrite found in Refl)) fires))
        readFiber (MkFiber component parent retired table (Unloading accumulator view outcome)) found =
          void (nothingIsNotJust (trans (sym (rewrite found in Refl)) fires))
        readFiber (MkFiber component parent retired table (Reloading [] accumulator view)) found =
          (origin ** rewrite found in Refl)
        readFiber (MkFiber (MkComponent (MkCoeffectSpec (key :: _) _) _ _) _ _ _
          (Reloading (_ :: _) _ _)) found = absurd key
        readFiber (MkFiber (MkComponent (MkCoeffectSpec [] distinct) provision program) parent retired table
          (Reloading (step :: rest) accumulator view)) found =
            callback (runStepEffect step NoDepValues
              (MkLocalState (effectAmbient origin) (restrictOwnedPreservingOrder @{keyEq} provision (effectTables origin actor)))) Refl
          where
            0 noDependencies : (selected : View Nat []) ->
              resolveEffectValues @{keyEq} [] selected origin = Just NoDepValues
            noDependencies EmptyView = Refl

            0 callback :
              (observed : Either Void
                (LocalState Void (const Unit) Unit provision,
                 LocalState Void (const Unit) Unit provision -> LocalState Void (const Unit) Unit provision)) ->
              runStepEffect step NoDepValues (MkLocalState (effectAmbient origin)
                (restrictOwnedPreservingOrder @{keyEq} provision (effectTables origin actor))) = observed ->
              (after : EffectState Nat Void (const Unit) Unit ** advanceRuntimeEffectMap nameEq keyEq actor first origin = Just after)
            callback (Left failure) exact = absurd failure
            callback (Right (local, inverse)) exact =
              (setEffectTable @{nameEq} actor (ownedValues (localTable local)) (setEffectAmbient (localWorld local) origin) **
                rewrite found in rewrite noDependencies view in rewrite exact in Refl)

        0 readPlayer : (observed : Maybe (Fiber Nat Void (const Unit) Unit Void)) ->
          lookupFiber @{nameEq} actor (registry first) = observed ->
          (after : EffectState Nat Void (const Unit) Unit ** advanceRuntimeEffectMap nameEq keyEq actor first origin = Just after)
        readPlayer Nothing found = void (nothingIsNotJust (trans (sym (rewrite found in Refl)) fires))
        readPlayer (Just fiber) found = readFiber fiber found

    0 unloadAt : (actor : Nat) -> (observedTag : RuleTag) ->
      applyAction @{nameEq} @{keyEq} (LUnload actor) first = Just (observedTag, end) ->
      (after : EffectState Nat Void (const Unit) Unit ** unloadRuntimeEffectMap nameEq keyEq actor first origin = Just after)
    unloadAt actor observedTag fires = readPlayer (lookupFiber @{nameEq} actor (registry first)) Refl
      where
        0 readPlayer : (observed : Maybe (Fiber Nat Void (const Unit) Unit Void)) ->
          lookupFiber @{nameEq} actor (registry first) = observed ->
          (after : EffectState Nat Void (const Unit) Unit ** unloadRuntimeEffectMap nameEq keyEq actor first origin = Just after)
        readPlayer Nothing found = void (nothingIsNotJust (trans (sym (rewrite found in Refl)) fires))
        readPlayer (Just (MkFiber component parent retired table (Inactive outcome))) found =
          void (nothingIsNotJust (trans (sym (rewrite found in Refl)) fires))
        readPlayer (Just (MkFiber component parent retired table (Reloading remaining acc view))) found =
          void (nothingIsNotJust (trans (sym (rewrite found in Refl)) fires))
        readPlayer (Just (MkFiber component parent retired table (Active acc view))) found =
          void (nothingIsNotJust (trans (sym (rewrite found in Refl)) fires))
        readPlayer (Just (MkFiber component parent retired table (Unloading acc view outcome))) found =
          (setEffectTable @{nameEq} actor
            (ownedValues (localTable (acc (MkLocalState (effectAmbient origin) (restrictOwnedPreservingOrder @{keyEq}
              (componentProvisions component) (effectTables origin actor))))))
            (setEffectAmbient (localWorld (acc (MkLocalState (effectAmbient origin) (restrictOwnedPreservingOrder @{keyEq}
              (componentProvisions component) (effectTables origin actor))))) origin) ** rewrite found in Refl)

    0 readAction : (act : Action Nat Void (const Unit) Unit Void) -> (observedTag : RuleTag) ->
      applyAction @{nameEq} @{keyEq} act first = Just (observedTag, end) ->
      (after : EffectState Nat Void (const Unit) Unit ** partialEffectMapFor nameEq keyEq act observedTag first origin = Just after)
    readAction (OInsert actor parent component) observedTag fires = (setEffectTable @{nameEq} actor emptyContext origin ** Refl)
    readAction (ORetire actor) observedTag fires = (origin ** Refl)
    readAction (ORemove actor) observedTag fires = (setEffectTable @{nameEq} actor emptyContext origin ** Refl)
    readAction (LBegin actor) observedTag fires = (origin ** Refl)
    readAction (LDivert actor) observedTag fires = (origin ** Refl)
    readAction (LLeave actor) observedTag fires = (origin ** Refl)
    readAction (LUnload actor) observedTag fires = unloadAt actor observedTag fires
    readAction (LAdvance actor) LIterTag fires = advanceAt actor LIterTag fires
    readAction (LAdvance actor) LFinishTag fires = advanceAt actor LFinishTag fires
    readAction (LAdvance actor) LDivertTag fires = advanceAt actor LDivertTag fires
    readAction (LAdvance actor) LRaiseTag fires = (origin ** Refl)
    readAction (LAdvance actor) OInsertTag fires = (origin ** Refl)
    readAction (LAdvance actor) ORetireTag fires = (origin ** Refl)
    readAction (LAdvance actor) ORemoveTag fires = (origin ** Refl)
    readAction (LAdvance actor) LBeginTag fires = (origin ** Refl)
    readAction (LAdvance actor) LLeaveTag fires = (origin ** Refl)
    readAction (LAdvance actor) LUnloadTag fires = (origin ** Refl)
