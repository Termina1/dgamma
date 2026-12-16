module DGamma.CP5L3R70ClosingForestCanonicalAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R10CheckedWordSite
import DGamma.CP5L3R10ConsumeSiteLaw
import DGamma.CP5L3R10WordSiteLaws
import DGamma.CP5L3R11CanonicalPresentOrigin
import DGamma.CP5L3R11SharedInactiveRootRenamed
import DGamma.CP5L3R70ClosingForest
import DGamma.CP5L3R70ClosingForestCanonical
import DGamma.CP5L3R70ClosingForestProtocol
import DGamma.CP5L3R70ClosingForestReduction
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

0 forestBirthRole : Nat -> ForestAction -> Type
forestBirthRole _ (OInsert n Root _) = Either (n = 0) (n = 1)
forestBirthRole _ (OInsert n (ChildOf _) _) = Either (n = 2) (n = 3)
forestBirthRole _ _ = Unit

0 forestBirthRoles : (side : Bool) -> L3R10WordSiteLaws forestBirthRole 0 (forestWord side)
forestBirthRoles side =
  L3R10WordLawsNext (Left Refl) $ L3R10WordLawsNext (Right Refl) $ L3R10WordLawsNext () $
  L3R10WordLawsNext (Left Refl) $ L3R10WordLawsNext () $ L3R10WordLawsNext () $
  L3R10WordLawsNext (Right Refl) $ L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $
  L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $
  L3R10WordLawsNext () $ L3R10WordLawsNext () L3R10WordLawsEnd

0 forestBirthRoleAt : (side : Bool) -> (action : ForestAction) ->
  (birth : LocatedActionOccurrence action (forestTrace side)) -> forestBirthRole (locatedActionOrdinal birth) action
forestBirthRoleAt side action birth = l3r10ConsumeSiteLaw {start = 0}
  (l3r10CheckedWordSite (forestLabels side) (locatedActionOrdinal birth) action
    (rawClosingActionAtLocated Nat Void Unit Void (const Unit) (forestTrace side) action birth))
  (forestBirthRoles side)

0 forestCanonicalLookup : (side : Bool) ->
  IndependentCanonicalSchedule Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys (forestTrace side) ->
  Nat -> Maybe (Fiber Nat Void (const Unit) Unit Void)
forestCanonicalLookup side capital actor = lookupFiber @{forestNames} actor (registry (canonicalFinal (canonicalSchedule capital)))

0 forestCanonicalOnlyRoots : (side : Bool) ->
  (capital : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys (forestTrace side)) ->
  (actor : Nat) -> (actor = 0 -> Void) -> (actor = 1 -> Void) -> forestCanonicalLookup side capital actor = Nothing
forestCanonicalOnlyRoots side capital actor notFirst notSecond = observe (forestCanonicalLookup side capital actor) Refl
  where
    0 observe : (row : Maybe (Fiber Nat Void (const Unit) Unit Void)) ->
      forestCanonicalLookup side capital actor = row -> row = Nothing
    observe Nothing _ = Refl
    observe (Just fiber) found = case l3r11CanonicalPresentOrigin forestNames forestKeys forestProtocol capital actor fiber found of
      Left (component ** birth) => case forestBirthRoleAt side (OInsert actor Root component) birth of
        Left first => void (notFirst first)
        Right second => void (notSecond second)
      Right (parent ** (_ ** (_, supported))) => case trans (sym (forestUnsupported side parent)) supported of
        Refl impossible

0 forestRootsNotWithdrawn : (side : Bool) ->
  (capital : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys (forestTrace side)) ->
  (actor : Nat) -> (actor = 2 -> Void) -> (actor = 3 -> Void) ->
  Elem actor (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule capital))) -> Void
forestRootsNotWithdrawn side capital actor notMiddle notLeaf member =
  case endpointNameHasWithdrawnGeneration (canonicalEndpoint (canonicalSchedule capital)) actor member of
    (stamp ** marked) =>
      case withdrawnRegistrationRemoved (canonicalRegistrationTree (canonicalSchedule capital)) (MkRegistrationGeneration actor stamp) marked of
        (parent ** component ** birth ** _) => case forestBirthRoleAt side (OInsert actor (ChildOf parent) component)
          (generatedRegistrationActionOccurrence birth) of
            Left middle => notMiddle middle
            Right leaf => notLeaf leaf


0 forestRootCell : ForestComponent -> Fiber Nat Void (const Unit) Unit Void
forestRootCell component = MkFiber component Root True emptyOwned (Inactive Nothing)

0 forestRootMetadata : Maybe (Fiber Nat Void (const Unit) Unit Void) -> Maybe (Parent Nat, Bool, ForestComponent)
forestRootMetadata = map (\fiber => (fiberParent fiber, retired fiber, fiberComponent fiber))

0 forestRootInactive : Maybe (Fiber Nat Void (const Unit) Unit Void) -> Maybe Bool
forestRootInactive = map (\fiber => isInactive (fiberLifecycle fiber))

0 forestOriginalRootControl : (component : ForestComponent) ->
  (observed : Maybe (Fiber Nat Void (const Unit) Unit Void)) ->
  forestRootMetadata observed = Just (Root, True, component) -> forestRootInactive observed = Just True ->
  FiberControlMaybeRelated (Just (forestRootCell component)) observed
forestOriginalRootControl component Nothing metadata _ = case metadata of Refl impossible
forestOriginalRootControl component (Just (MkFiber actual role flag table phase)) metadata inactive =
  attach role flag actual table phase (justInjective metadata) (justInjective inactive)
  where
    0 attach : (p : Parent Nat) -> (r : Bool) -> (c : ForestComponent) ->
      (owned : OwnedTable Void (const Unit) (componentProvisions c)) ->
      (lifecycle : Lifecycle Void (const Unit) Unit Void Nat (dependencies (componentDependencies c)) (componentProvisions c)) ->
      (p, r, c) = (Root, True, component) -> isInactive lifecycle = True ->
      FiberControlMaybeRelated (Just (forestRootCell component)) (Just (MkFiber c p r owned lifecycle))
    attach _ _ _ owned (Inactive Nothing) Refl _ = SomeControlFibers
      (FibersControlRelated Root Root True True emptyOwned owned
        (Inactive Nothing) (Inactive Nothing) Refl Refl (InactiveControls Refl))
    attach _ _ _ _ (Inactive (Just failure)) _ _ = absurd failure
    attach _ _ _ _ (Reloading _ _ _) _ inactive = case inactive of Refl impossible
    attach _ _ _ _ (Active _ _) _ inactive = case inactive of Refl impossible
    attach _ _ _ _ (Unloading _ _ _) _ inactive = case inactive of Refl impossible

0 forestShortOriginal : (side : Bool) -> FiberControlMaybeRelated (Just (forestRootCell forestShort)) (forestLookup side 0)
forestShortOriginal side = forestOriginalRootControl forestShort (forestLookup side 0) (metadata side) (phase side)
  where
    0 metadata : (s : Bool) -> forestRootMetadata (forestLookup s 0) = Just (Root, True, forestShort)
    metadata False = Refl
    metadata True = Refl

    0 phase : (s : Bool) -> forestRootInactive (forestLookup s 0) = Just True
    phase False = Refl
    phase True = Refl

0 forestLongOriginal : (side : Bool) -> FiberControlMaybeRelated (Just (forestRootCell forestLong)) (forestLookup side 1)
forestLongOriginal side = forestOriginalRootControl forestLong (forestLookup side 1) (metadata side) (phase side)
  where
    0 metadata : (s : Bool) -> forestRootMetadata (forestLookup s 1) = Just (Root, True, forestLong)
    metadata False = Refl
    metadata True = Refl

    0 phase : (s : Bool) -> forestRootInactive (forestLookup s 1) = Just True
    phase False = Refl
    phase True = Refl

0 forestNotZero : {n : Nat} -> S n = 0 -> Void
forestNotZero Refl impossible

0 forestNotOne : {n : Nat} -> S (S n) = 1 -> Void
forestNotOne Refl impossible

0 forestShortCanonical : (side : Bool) ->
  (capital : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys (forestTrace side)) ->
  FiberControlMaybeRelated (Just (forestRootCell forestShort)) (forestCanonicalLookup side capital 0)
forestShortCanonical side capital = fiberControlMaybeTransitive (forestShortOriginal side)
  (endpointControlsOutside (canonicalEndpoint (canonicalSchedule capital)) 0
    (forestRootsNotWithdrawn side capital 0 (\prf => forestNotZero (sym prf)) (\prf => forestNotZero (sym prf))))

0 forestLongCanonical : (side : Bool) ->
  (capital : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys (forestTrace side)) ->
  FiberControlMaybeRelated (Just (forestRootCell forestLong)) (forestCanonicalLookup side capital 1)
forestLongCanonical side capital = fiberControlMaybeTransitive (forestLongOriginal side)
  (endpointControlsOutside (canonicalEndpoint (canonicalSchedule capital)) 1
    (forestRootsNotWithdrawn side capital 1 (\prf => forestNotOne (sym prf)) (\prf => forestNotOne (sym prf))))


0 forestAbsentRelation : {left, right : Maybe (Fiber Nat Void (const Unit) Unit Void)} ->
  left = Nothing -> right = Nothing -> MaybeFiberRelatedBy identityNameBijection left right
forestAbsentRelation Refl Refl = RenamedAbsent

0 forestCanonicalControls :
  (left : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys (forestTrace False)) ->
  (right : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys (forestTrace True)) ->
  (actor : Nat) -> MaybeFiberRelatedBy identityNameBijection
    (forestCanonicalLookup False left actor) (forestCanonicalLookup True right actor)
forestCanonicalControls left right Z = l3r11SharedInactiveRootRenamed identityNameBijection
  (forestShortCanonical False left) (forestShortCanonical True right)
forestCanonicalControls left right (S Z) = l3r11SharedInactiveRootRenamed identityNameBijection
  (forestLongCanonical False left) (forestLongCanonical True right)
forestCanonicalControls left right actor@(S (S n)) = forestAbsentRelation
  (forestCanonicalOnlyRoots False left actor forestNotZero forestNotOne)
  (forestCanonicalOnlyRoots True right actor forestNotZero forestNotOne)

0 forestAmbient : (left, right : ForestState) -> worldState left = worldState right
forestAmbient (MkSystemState () _) (MkSystemState () _) = Refl

||| The canonical endpoints really agree, not just in the ambient world:
||| neither has a generated row, and both keep the two exact root controls.
export
0 forestCanonicalAgreement :
  (left : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys (forestTrace False)) ->
  (right : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys (forestTrace True)) ->
  SystemEquivalentByRenaming Nat Void Unit Void (const Unit) forestNames forestKeys identityNameBijection
    (canonicalFinal (canonicalSchedule left)) (canonicalFinal (canonicalSchedule right))
forestCanonicalAgreement left right = MkSystemEquivalentByRenaming
  (forestAmbient (canonicalFinal (canonicalSchedule left)) (canonicalFinal (canonicalSchedule right)))
  (\_, k => absurd k) (forestCanonicalControls left right)
