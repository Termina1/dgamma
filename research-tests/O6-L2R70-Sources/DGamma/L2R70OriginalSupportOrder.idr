module DGamma.L2R70OriginalSupportOrder

import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Equality.Core
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R36SupportAtCell
import DGamma.L2R70OriginalEndpointRows
import DGamma.L2R70OriginalSupportPath
import DGamma.L2R70OriginalSupportSound
import DGamma.L2R70PresentInOriginalOrder

%default total
%unbound_implicits off

||| Genuine nonempty CP3 support order. Soundness computes support,
||| completeness inverts its native absent branch, and paths obey Eq-62.
export
0 originalSupportOrder : {state : SystemState Nat Bool (\_ => Unit) Unit String} -> (rows : OriginalEndpointRows state) ->
  LinearizesSupport Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) state [0,3,5,6,8]
originalSupportOrder {state} rows = MkLinearizesSupport unique (\n, at => originalSupportSound rows n at) complete ordered
  where
    0 unique : UniqueKeys (the (List Nat) [0,3,5,6,8])
    unique = UniqueCons (elemDecFalseNotElem @{fst fixtureDictionaries} 0 [3,5,6,8] Refl)
      (UniqueCons (elemDecFalseNotElem @{fst fixtureDictionaries} 3 [5,6,8] Refl)
        (UniqueCons (elemDecFalseNotElem @{fst fixtureDictionaries} 5 [6,8] Refl)
          (UniqueCons (elemDecFalseNotElem @{fst fixtureDictionaries} 6 [8] Refl) (UniqueCons absurd UniqueNil))))

    0 complete : (n : Nat) -> isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} n state = True -> Elem n [0,3,5,6,8]
    complete n supported = observed (lookupFiber @{fst fixtureDictionaries} n (registry state)) Refl
      where
        0 observed : (cell : Maybe (Fiber Nat Bool (\_ => Unit) Unit String)) ->
          (0 read : lookupFiber @{fst fixtureDictionaries} n (registry state) = cell) -> Elem n [0,3,5,6,8]
        observed Nothing read = absurd (trans (sym (computedSupportAtAbsent (fst fixtureDictionaries) (snd fixtureDictionaries)
          n state read)) supported)
        observed (Just cell) read = presentInOriginalOrder rows n cell read

    0 ordered : (lower, upper : Nat) -> SupportPath (fst fixtureDictionaries) state lower upper ->
      Elem lower [0,3,5,6,8] -> Elem upper [0,3,5,6,8] -> BeforeIn lower upper [0,3,5,6,8]
    ordered lower upper path _ _ = case originalSupportPath rows path of
      Left (low, high) => replace {p = \earlier => BeforeIn earlier upper [0,3,5,6,8]} (sym low)
        (replace {p = \later => BeforeIn 0 later [0,3,5,6,8]} (sym high) (BeforeHere Here))
      Right (low, high) => replace {p = \earlier => BeforeIn earlier upper [0,3,5,6,8]} (sym low)
        (replace {p = \later => BeforeIn 5 later [0,3,5,6,8]} (sym high) (BeforeThere (BeforeThere (BeforeHere Here))))
