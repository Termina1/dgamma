module DGamma.L2R24CompactFront

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6FrontNormal
import DGamma.L2R8NativeWords
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireSpine
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R22GroupFront
import DGamma.L2R23GroupRanks
import DGamma.L2R23TwoDelay
import DGamma.L2R23TwoDelayMeasure
import DGamma.L2R24MeasuredIteration
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Explicit observations of each latest matching birth in the true compact
||| three-entry catalog. Distinct names are an independent source condition,
||| not a target front/disposition witness or a proof-dictionary equality.
export
0 compactThreeOrigins : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (seed, second, third : name) ->
  (a, b, d : Component key value world error) -> (cut : Nat) ->
  (0 before2 : Not (second = seed)) -> (0 before3a : Not (third = seed)) -> (0 before3b : Not (third = second)) ->
  (rootOriginAt ne seed cut [MkRootCatalogEntry cut seed a, MkRootCatalogEntry (S cut) second b, MkRootCatalogEntry (S (S cut)) third d] = Just cut,
   rootOriginAt ne second (S cut) [MkRootCatalogEntry cut seed a, MkRootCatalogEntry (S cut) second b, MkRootCatalogEntry (S (S cut)) third d] = Just (S cut),
   rootOriginAt ne third (S (S cut)) [MkRootCatalogEntry cut seed a, MkRootCatalogEntry (S cut) second b, MkRootCatalogEntry (S (S cut)) third d] = Just (S (S cut)))
compactThreeOrigins ne seed second third a b d cut before2 before3a before3b =
  (rewrite atSelf cut in rewrite same seed (decEq @{ne} seed seed) in rewrite above cut in rewrite twoAbove cut in Refl,
   rewrite belowOne cut in rewrite different (decEq @{ne} second seed) before2 in
     rewrite atSelf (S cut) in rewrite same second (decEq @{ne} second second) in rewrite above (S cut) in Refl,
   rewrite belowTwo cut in rewrite different (decEq @{ne} third seed) before3a in
     rewrite belowOne (S cut) in rewrite different (decEq @{ne} third second) before3b in
       rewrite atSelf (S (S cut)) in rewrite same third (decEq @{ne} third third) in Refl)
  where
    0 same : (x : name) -> (answer : Dec (x = x)) -> isYes answer = True
    same x (Yes ok) = Refl
    same x (No contra) = void (contra Refl)
    0 different : {x,y : name} -> (answer : Dec (x = y)) -> (0 cannot : Not (x = y)) -> isYes answer = False
    different (Yes ok) cannot = void (cannot ok)
    different (No contra) cannot = Refl
    0 atSelf : (x : Nat) -> (x <= x) = True
    atSelf Z = Refl
    atSelf (S x) = atSelf x
    0 above : (x : Nat) -> (S x <= x) = False
    above Z = Refl
    above (S x) = above x
    0 twoAbove : (x : Nat) -> (S (S x) <= x) = False
    twoAbove Z = Refl
    twoAbove (S x) = twoAbove x
    0 belowOne : (x : Nat) -> (x <= S x) = True
    belowOne Z = Refl
    belowOne (S x) = belowOne x
    0 belowTwo : (x : Nat) -> (x <= S (S x)) = True
    belowTwo Z = Refl
    belowTwo (S x) = belowTwo x

||| The three real compact root origins are all forced, from actual scanner
||| anchors and membership derived from the complete native catalog.
export
0 compactForcedOrigins : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {trace : Transitions initial final} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (seed, second, third : name) ->
  (a, b, d : Component key value world error) -> (cut : Nat) ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (0 before2 : Not (second = seed)) -> (0 before3a : Not (third = seed)) -> (0 before3b : Not (third = second)) ->
  (0 catalog : scanRootCatalog 0 whole = [MkRootCatalogEntry cut seed a, MkRootCatalogEntry (S cut) second b, MkRootCatalogEntry (S (S cut)) third d]) ->
  (0 anchored : (item : RootCatalogEntry name key world error value) -> (0 hit : Elem item (scanRootCatalog 0 whole)) ->
    anchorOf ne ke whole (catalogOrdinal item) = Just cut) ->
  (originForced ne ke whole (rootOriginAt ne seed cut (scanRootCatalog 0 whole)) = True,
   originForced ne ke whole (rootOriginAt ne second (S cut) (scanRootCatalog 0 whole)) = True,
   originForced ne ke whole (rootOriginAt ne third (S (S cut)) (scanRootCatalog 0 whole)) = True)
compactForcedOrigins {name} {key} {world} {error} {value} ne ke seed second third a b d cut whole before2 before3a before3b catalog anchored =
  case compactThreeOrigins ne seed second third a b d cut before2 before3a before3b of
    (one, two, three) => (forcedOne (MkRootCatalogEntry cut seed a) Here one,
      forcedOne (MkRootCatalogEntry (S cut) second b) (There Here) two,
      forcedOne (MkRootCatalogEntry (S (S cut)) third d) (There (There Here)) three)
  where
    0 entries : List (RootCatalogEntry name key world error value)
    entries = [MkRootCatalogEntry cut seed a, MkRootCatalogEntry (S cut) second b, MkRootCatalogEntry (S (S cut)) third d]
    0 forcedOne : (item : RootCatalogEntry name key world error value) -> (0 hit : Elem item entries) ->
      (0 origin : rootOriginAt ne (catalogRoot item) (catalogOrdinal item) entries = Just (catalogOrdinal item)) ->
      originForced ne ke whole (rootOriginAt ne (catalogRoot item) (catalogOrdinal item) (scanRootCatalog 0 whole)) = True
    forcedOne item hit origin = trans (cong (originForced ne ke whole)
      (trans (cong (rootOriginAt ne (catalogRoot item) (catalogOrdinal item)) catalog) origin))
      (rewrite anchored item (replace {p = Elem item} (sym catalog) hit) in Refl)

||| The front predicates inspect actual sources and labels; fix the WHOLE
||| trail used for observers, and scan the traversed chain directly.
export
0 frontOnCheckedChain : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final, first, last : SystemState name key value world error} -> {wholeTrace : Transitions initial final} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value wholeTrace) ->
  (ordinal : Nat) -> (seen : Bool) -> Transitions first last -> (Bool, Bool)
frontOnCheckedChain ne ke whole ordinal seen NoTransitions = (True, True)
frontOnCheckedChain {name} {key} {world} {error} {value} {first} ne ke whole ordinal seen
  (MoreTransitions (Fired wn wk action tag checked) tail) = frontControlHead
    (not (seen && DGamma.CP5AvailabilityAwarePlacement.rootInputAtSource name key world error value ne action first &&
      not (originForced ne ke whole (rootOriginAt ne (actionOwner action) ordinal (scanRootCatalog 0 whole)))))
    (not (rootControlAction action && DGamma.CP5AvailabilityAwarePlacement.rootInputAtSource name key world error value ne action first &&
      originForced ne ke whole (rootOriginAt ne (actionOwner action) ordinal (scanRootCatalog 0 whole))))
    (frontOnCheckedChain ne ke whole (S ordinal) (seen || isLifecycleAction action) tail)

||| Compare observations on one native chain, not two availability witnesses
||| themselves. Erased below: no proof irrelevance or dictionary equality.
export
0 frontReadsCheckedChain : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final, source, last : SystemState name key value world error} ->
  {wholeTrace : Transitions initial final} -> {rest : Transitions source last} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value wholeTrace) ->
  (ordinal : Nat) -> (seen : Bool) ->
  (actual : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value rest) ->
  scanFrontDisposition ne ke whole ordinal seen actual = frontOnCheckedChain ne ke whole ordinal seen rest
frontReadsCheckedChain ne ke whole ordinal seen (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) = Refl
frontReadsCheckedChain {name} {key} {world} {error} {value} ne ke whole ordinal seen
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired wn wk action tag checked) rest tail) =
  cong (frontControlHead
    (not (seen && DGamma.CP5AvailabilityAwarePlacement.rootInputAtSource name key world error value ne action source &&
      not (originForced ne ke whole (rootOriginAt ne (actionOwner action) ordinal (scanRootCatalog 0 whole)))))
    (not (rootControlAction action && DGamma.CP5AvailabilityAwarePlacement.rootInputAtSource name key world error value ne action source &&
      originForced ne ke whole (rootOriginAt ne (actionOwner action) ordinal (scanRootCatalog 0 whole)))))
    (frontReadsCheckedChain ne ke whole (S ordinal) (seen || isLifecycleAction action) tail)
