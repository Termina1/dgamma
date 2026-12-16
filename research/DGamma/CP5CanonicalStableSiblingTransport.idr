module DGamma.CP5CanonicalStableSiblingTransport

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalStableRenaming
import DGamma.CP5CanonicalStableSibling
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Data.Nat
import Data.Nat.Order.Properties
import Decidable.Equality

%default total
%unbound_implicits off

private
0 childParentsReadback : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b, parentL, parentR : name} -> {c, d : Component key value world error} ->
  the (Action name key value world error) (OInsert a (ChildOf parentL) c) = OInsert b (ChildOf parentR) d -> parentL = parentR
childParentsReadback Refl = Refl

private
0 mappedParentEq : {name : Type} -> (ne : DecEq name) -> (renaming : NameBijection name) ->
  (pl, ql, pr, qr : name) -> renameForward renaming pl = pr -> renameForward renaming ql = qr ->
  sameName ne pl ql = sameName ne pr qr
mappedParentEq ne renaming pl ql pr qr pEq qEq with (decEq @{ne} pl ql)
  mappedParentEq ne renaming pl pl pr qr pEq qEq | Yes Refl with (decEq @{ne} pr qr)
    mappedParentEq ne renaming pl pl pr qr pEq qEq | Yes Refl | Yes _ = Refl
    mappedParentEq ne renaming pl pl pr qr pEq qEq | Yes Refl | No apart = void (apart (trans (sym pEq) qEq))
  mappedParentEq ne renaming pl ql pr qr pEq qEq | No distinct with (decEq @{ne} pr qr)
    mappedParentEq ne renaming pl ql pr qr pEq qEq | No distinct | Yes same = void (distinct
      (trans (sym (renameLeftInverse renaming pl)) (trans (cong (renameBackward renaming) (trans pEq (trans same (sym qEq))))
        (renameLeftInverse renaming ql))))
    mappedParentEq ne renaming pl ql pr qr pEq qEq | No distinct | No _ = Refl

private
0 sameNameRead : {name : Type} -> (ne : DecEq name) -> (a, b : name) -> sameName ne a b = True -> a = b
sameNameRead ne a b same with (decEq @{ne} a b)
  sameNameRead ne a b same | Yes exact = exact
  sameNameRead ne a b Refl | No _ impossible

private
0 ltReadback : (a, b : Nat) -> lt a b = True -> LT a b
ltReadback a b = lteIsLTE (S a) b

private
0 ltWriteback : (a, b : Nat) -> LT a b -> lt a b = True
ltWriteback a b = LteIslte (S a) b

private
0 ltBoth : (a, b, c, d : Nat) -> (LT a b -> LT c d) -> (LT c d -> LT a b) -> lt a b = lt c d
ltBoth a b c d forth back = decide (lt a b) Refl (lt c d) Refl
  where
    0 decide : (l : Bool) -> lt a b = l -> (r : Bool) -> lt c d = r -> l = r
    decide True old True new = Refl
    decide False old False new = Refl
    decide True old False new = trans (sym (ltWriteback c d (forth (ltReadback a b old)))) new
    decide False old True new = trans (sym old) (ltWriteback a b (back (ltReadback c d new)))

||| The actual precedence predicate on two sibling insertions agrees across
||| accepted namespaces. Physical birth ordinals may differ arbitrarily;
||| the comparison is read back via the common activation-local slot order.
export
0 pairedSiblingGuardPrecedence : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (births : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))) ->
  (premisesL : CanonicalizationPremises name key world error value protocol ne ke left) ->
  (premisesR : CanonicalizationPremises name key world error value protocol ne ke right) ->
  UniqueRawNameInsertions name key world error value ne ke left ->
  UniqueRawNameInsertions name key world error value ne ke right ->
  ClosingFreeReduction name key world error value protocol ne ke left -> ClosingFreeReduction name key world error value protocol ne ke right ->
  (xl, yl, xr, yr : RegistrationEvent name key world error value) ->
  Elem xl (leftChronology births) -> Elem yl (leftChronology births) -> Elem xr (rightChronology births) -> Elem yr (rightChronology births) ->
  RegistrationEventMatch (generatedGenerationBijection inputs) xl xr -> RegistrationEventMatch (generatedGenerationBijection inputs) yl yr ->
  (sameName ne (eventParent xl) (eventParent yl) && lt (generationBirthOrdinal (eventChildGeneration xl)) (generationBirthOrdinal (eventChildGeneration yl))) =
  (sameName ne (eventParent xr) (eventParent yr) && lt (generationBirthOrdinal (eventChildGeneration xr)) (generationBirthOrdinal (eventChildGeneration yr)))
pairedSiblingGuardPrecedence ne ke protocol left right inputs births premisesL premisesR uniqueL uniqueR reductionL reductionR xl yl xr yr pxl pyl pxr pyr mx my =
  decide (sameName ne (eventParent xl) (eventParent yl)) Refl
    (mappedParentEq ne (tapeNameBijection renaming) (eventParent xl) (eventParent yl) (eventParent xr) (eventParent yr)
      (childParentsReadback (stableRenamedRetainedInsert ne ke protocol left right inputs births premisesL premisesR uniqueL uniqueR
        reductionL reductionR renaming xl xr pxl pxr mx))
      (childParentsReadback (stableRenamedRetainedInsert ne ke protocol left right inputs births premisesL premisesR uniqueL uniqueR
        reductionL reductionR renaming yl yr pyl pyr my)))
  where
    0 renaming : StableTapeRenaming inputs births
    renaming = nativeStableTapeRenaming ne ke left right inputs births uniqueL uniqueR

    0 decide : (same : Bool) -> sameName ne (eventParent xl) (eventParent yl) = same ->
      sameName ne (eventParent xl) (eventParent yl) = sameName ne (eventParent xr) (eventParent yr) ->
      (sameName ne (eventParent xl) (eventParent yl) && lt (generationBirthOrdinal (eventChildGeneration xl)) (generationBirthOrdinal (eventChildGeneration yl))) =
      (sameName ne (eventParent xr) (eventParent yr) && lt (generationBirthOrdinal (eventChildGeneration xr)) (generationBirthOrdinal (eventChildGeneration yr)))
    decide False exact sides = rewrite sym sides in rewrite exact in Refl
    decide True exact sides = rewrite sym sides in rewrite exact in compare (sameNameRead ne (eventParent xl) (eventParent yl) exact)
      (sameNameRead ne (eventParent xr) (eventParent yr) (trans (sym sides) exact))
      where
        0 compare : eventParent xl = eventParent yl -> eventParent xr = eventParent yr ->
          lt (generationBirthOrdinal (eventChildGeneration xl)) (generationBirthOrdinal (eventChildGeneration yl)) =
            lt (generationBirthOrdinal (eventChildGeneration xr)) (generationBirthOrdinal (eventChildGeneration yr))
        compare parentsL parentsR = ltBoth _ _ _ _
          (\physical => snd rightLogical (replace {p = \rhs => LT (eventChildPosition xr) rhs} (matchedPerActivationPosition my)
            (replace {p = \lhs => LT lhs (eventChildPosition yl)} (matchedPerActivationPosition mx) (fst leftLogical physical))))
          (\physical => snd leftLogical (replace {p = \rhs => LT (eventChildPosition xl) rhs} (sym (matchedPerActivationPosition my))
            (replace {p = \lhs => LT lhs (eventChildPosition yr)} (sym (matchedPerActivationPosition mx)) (fst rightLogical physical))))
          where
            0 leftLogical : (LT (generationBirthOrdinal (eventChildGeneration xl)) (generationBirthOrdinal (eventChildGeneration yl)) -> LT (eventChildPosition xl) (eventChildPosition yl),
              LT (eventChildPosition xl) (eventChildPosition yl) -> LT (generationBirthOrdinal (eventChildGeneration xl)) (generationBirthOrdinal (eventChildGeneration yl)))
            leftLogical = nativeSiblingOrderIsLogical ne ke protocol left (replayAligned (chainReplayCapital premisesL)) (replayDiscipline (chainReplayCapital premisesL))
              (leftChronology births) (leftChronologyScan births) uniqueL xl yl pxl pyl parentsL

            0 rightLogical : (LT (generationBirthOrdinal (eventChildGeneration xr)) (generationBirthOrdinal (eventChildGeneration yr)) -> LT (eventChildPosition xr) (eventChildPosition yr),
              LT (eventChildPosition xr) (eventChildPosition yr) -> LT (generationBirthOrdinal (eventChildGeneration xr)) (generationBirthOrdinal (eventChildGeneration yr)))
            rightLogical = nativeSiblingOrderIsLogical ne ke protocol right (replayAligned (chainReplayCapital premisesR)) (replayDiscipline (chainReplayCapital premisesR))
              (rightChronology births) (rightChronologyScan births) uniqueR xr yr pxr pyr parentsR
