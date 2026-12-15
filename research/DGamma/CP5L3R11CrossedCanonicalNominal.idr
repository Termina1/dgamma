module DGamma.CP5L3R11CrossedCanonicalNominal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedCanonicalNonRootAbsent
import DGamma.CP5L3R11CrossedCanonicalRootControl
import DGamma.CP5L3R11SharedInactiveRootRenamed
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Any supplied actual canonical outputs are nominally equivalent under
||| every map fixing root 0. No equality to a separately replayed projection
||| is used. This is canonical endpoint compatibility, not the original
||| target, replayed bridge, or a producer of either capital.
public export
0 l3r11CrossedCanonicalNominal : (sideL, sideR : Bool) ->
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  (leftCapital : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) protocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach sideL)))) ->
  (rightCapital : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) protocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  (mapping : NameBijection Nat) -> (0 fixesRoot : renameForward mapping 0 = 0) ->
  SystemEquivalentByRenaming Nat Void Unit Void (const Unit) (the (DecEq Nat) %search) (the (DecEq Void) %search)
    mapping (canonicalFinal (canonicalSchedule leftCapital)) (canonicalFinal (canonicalSchedule rightCapital))
l3r11CrossedCanonicalNominal sideL sideR protocol leftCapital rightCapital mapping fixesRoot =
  MkSystemEquivalentByRenaming
    (sameAmbient (canonicalFinal (canonicalSchedule leftCapital)) (canonicalFinal (canonicalSchedule rightCapital)))
    (\_, k => absurd k) controls
  where
    0 sameAmbient : (left, right : SystemState Nat Void (const Unit) Unit Void) -> worldState left = worldState right
    sameAmbient (MkSystemState () _) (MkSystemState () _) = Refl

    leftRow : Nat -> Maybe (Fiber Nat Void (const Unit) Unit Void)
    leftRow actor = lookupFiber @{the (DecEq Nat) %search} actor (registry (canonicalFinal (canonicalSchedule leftCapital)))

    rightRow : Nat -> Maybe (Fiber Nat Void (const Unit) Unit Void)
    rightRow actor = lookupFiber @{the (DecEq Nat) %search} actor (registry (canonicalFinal (canonicalSchedule rightCapital)))

    0 noZero : {n : Nat} -> S n = 0 -> Void
    noZero Refl impossible

    0 controls : (actor : Nat) -> MaybeFiberRelatedBy mapping (leftRow actor) (rightRow (renameForward mapping actor))
    controls Z = replace {p = \selected => MaybeFiberRelatedBy mapping (leftRow 0) (rightRow selected)}
      (sym fixesRoot) (l3r11SharedInactiveRootRenamed mapping
        (l3r11CrossedCanonicalRootControl sideL protocol leftCapital)
        (l3r11CrossedCanonicalRootControl sideR protocol rightCapital))
    controls (S actor) =
      replace {p = \left => MaybeFiberRelatedBy mapping left (rightRow (renameForward mapping (S actor)))}
        (sym (l3r11CrossedCanonicalNonRootAbsent sideL protocol leftCapital (S actor) noZero))
        (replace {p = MaybeFiberRelatedBy mapping Nothing}
          (sym (l3r11CrossedCanonicalNonRootAbsent sideR protocol rightCapital (renameForward mapping (S actor))
            (\rightZero => noZero (trans (sym (renameLeftInverse mapping (S actor)))
              (trans (cong (renameBackward mapping) (trans rightZero (sym fixesRoot))) (renameLeftInverse mapping 0))))))
          RenamedAbsent)
