module DGamma.CP5L3R55ResolveDemandFrame

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R52ViewProviderAt
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Only the tables named in the fixed view matter to this resolver.
public export
0 l3r55ResolveDemandFrame :
  {name, key, world : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (deps : List key) -> (view : View name deps) ->
  (before, afterState : EffectState name key value world) ->
  ((wanted : key) -> (atKey : Elem wanted deps) ->
    bindings (effectTables before (l3r52ViewProviderAt view atKey)) =
    bindings (effectTables afterState (l3r52ViewProviderAt view atKey))) ->
  resolveEffectValues @{keyEq} deps view before = resolveEffectValues @{keyEq} deps view afterState
l3r55ResolveDemandFrame keyEq [] EmptyView before afterState framed = Refl
l3r55ResolveDemandFrame {key} {value} keyEq (k :: ks) (ProviderView provider tailView) before afterState framed =
  observe (lookupBinding @{keyEq} k (effectTables before provider)) Refl
    (lookupFrame (effectTables before provider) (effectTables afterState provider) (framed k Here))
  where
    0 lookupFrame : (left, right : CoeffectContext key value) -> bindings left = bindings right ->
      lookupBinding @{keyEq} k left = lookupBinding @{keyEq} k right
    lookupFrame (MkCoeffectContext _ _) (MkCoeffectContext _ _) exact = cong (lookupEntries @{keyEq} k) exact

    0 observe : (seen : Maybe (value k)) -> lookupBinding @{keyEq} k (effectTables before provider) = seen ->
      lookupBinding @{keyEq} k (effectTables before provider) = lookupBinding @{keyEq} k (effectTables afterState provider) ->
      resolveEffectValues @{keyEq} (k :: ks) (ProviderView provider tailView) before =
      resolveEffectValues @{keyEq} (k :: ks) (ProviderView provider tailView) afterState
    observe Nothing exact equal = rewrite exact in rewrite trans (sym equal) exact in Refl
    observe (Just v) exact equal = rewrite exact in rewrite trans (sym equal) exact in
      cong (map (OneDepValue v)) (l3r55ResolveDemandFrame keyEq ks tailView before afterState
        (\wanted, later => framed wanted (There later)))
