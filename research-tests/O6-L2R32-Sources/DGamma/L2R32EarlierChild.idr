module DGamma.L2R32EarlierChild

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R23ChainWord
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R29Occupancy
import DGamma.L2R32LocatedWord
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Alternate early native branch: parent has genuinely finished and both
||| children survive; child 1 starts its own (empty) program before any
||| sibling retirement. This fixture is NOT the primary A-last endpoint.
public export
earlierChildBranchEnd : SystemState Nat Bool (\key => Unit) Unit String
earlierChildBranchEnd = MkSystemState () (replaceBinding @{fst fixtureDictionaries} 1
  (setFiberLifecycle (freshFiber (anchorComponent True) (ChildOf 0)) (Reloading [] id EmptyView))
  (registry (registeredState 6)))

||| Native checked LBegin by the generated child, not only parent life.
public export
0 earlierChildBegins : Transition (registeredState 6) earlierChildBranchEnd
earlierChildBegins = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 1) LBeginTag Refl

public export
0 earlierChildBranch : Transitions (registeredState 0) earlierChildBranchEnd
earlierChildBranch = MoreTransitions (registeredEdge 0) (MoreTransitions (registeredEdge 1) (MoreTransitions (registeredEdge 2)
  (MoreTransitions (registeredEdge 3) (MoreTransitions (registeredEdge 4) (MoreTransitions (registeredEdge 5)
    (MoreTransitions earlierChildBegins NoTransitions))))))

||| The two actual generated child occurrences in the earlier branch.
export
0 earlierLocatedChildren :
  (LocatedGeneratedRegistration 1 0 (anchorComponent True) earlierChildBranch,
   LocatedGeneratedRegistration 2 0 (anchorComponent False) earlierChildBranch)
earlierLocatedChildren =
  (MkLocatedGeneratedRegistration (registeredState 2) (registeredState 3)
     (MoreTransitions (registeredEdge 0) (MoreTransitions (registeredEdge 1) NoTransitions))
     (registeredEdge 2)
     (MoreTransitions (registeredEdge 3) (MoreTransitions (registeredEdge 4) (MoreTransitions (registeredEdge 5)
       (MoreTransitions earlierChildBegins NoTransitions)))) Refl Refl,
   MkLocatedGeneratedRegistration (registeredState 4) (registeredState 5)
     (MoreTransitions (registeredEdge 0) (MoreTransitions (registeredEdge 1) (MoreTransitions (registeredEdge 2)
       (MoreTransitions (registeredEdge 3) NoTransitions))))
     (registeredEdge 4) (MoreTransitions (registeredEdge 5) (MoreTransitions earlierChildBegins NoTransitions)) Refl Refl)

||| Earlier endpoint inversion by actual lookup membership. A surviving
||| ChildOf cell is one of the two real registrations, with parent 0.
export
0 earlierChildSources : (n, parent : Nat) -> (fiber : Fiber Nat Bool (\k => Unit) Unit String) ->
  (0 found : lookupFiber @{fst fixtureDictionaries} n (registry earlierChildBranchEnd) = Just fiber) ->
  (0 declared : fiberParent fiber = ChildOf parent) -> Either (n = 1, parent = 0) (n = 2, parent = 0)
earlierChildSources n parent fiber found declared =
  pick (registryFibers {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit} (registry earlierChildBranchEnd))
    allSources (lookupFiberInRegistryEntries (fst fixtureDictionaries) (registry earlierChildBranchEnd) n fiber found) declared
  where
    property : Binding Nat (FiberAt Nat Bool (\k => Unit) Unit String) -> Type
    property (Bind actor localFiber) = fiberParent localFiber = ChildOf parent -> Either (actor = 1, parent = 0) (actor = 2, parent = 0)
    givenParent : Parent Nat -> Nat
    givenParent Root = 0
    givenParent (ChildOf p) = p
    0 bSource : ChildOf (the Nat 0) = ChildOf parent -> Either (the Nat 2 = 1, parent = 0) (the Nat 2 = 2, parent = 0)
    bSource eq = Right (Refl, sym (cong givenParent eq))
    0 aSource : ChildOf (the Nat 0) = ChildOf parent -> Either (the Nat 1 = 1, parent = 0) (the Nat 1 = 2, parent = 0)
    aSource eq = Left (Refl, sym (cong givenParent eq))
    0 rootSource : Root {name = Nat} = ChildOf parent -> Either (the Nat 0 = 1, parent = 0) (the Nat 0 = 2, parent = 0)
    rootSource eq = case eq of Refl impossible
    0 allSources : All property (registryFibers {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit} (registry earlierChildBranchEnd))
    allSources = (\parentEq => bSource parentEq) :: (\parentEq => aSource parentEq) :: (\parentEq => rootSource parentEq) :: []
    0 pick : (entries : List (Binding Nat (FiberAt Nat Bool (\k => Unit) Unit String))) -> (0 cases : All property entries) ->
      (0 present : Elem (Bind n fiber) entries) -> fiberParent fiber = ChildOf parent -> Either (n = 1, parent = 0) (n = 2, parent = 0)
    pick [] [] present eq = absurd present
    pick (_ :: rest) (here :: _) Here eq = here eq
    pick (_ :: rest) (_ :: later) (There present) eq = pick rest later present eq

||| This earlier branch really has an own-lifecycle occurrence for Child1.
||| Every real lifecycle is accounted for, including older parent actions.
export
0 earlierLifeSites : (ordinal : Nat) -> (act : Action Nat Bool (\k => Unit) Unit String) ->
  (0 seen : wordSlot ordinal (chainWord earlierChildBranch) = Just act) -> (0 life : isLifecycleAction act = True) ->
  Either (actionOwner act = 0) (actionOwner act = 1, ordinal = 6)
earlierLifeSites Z act seen life = case seen of Refl => void (absurd life)
earlierLifeSites (S Z) act seen life = case seen of Refl => Left Refl
earlierLifeSites (S (S Z)) act seen life = case seen of Refl => void (absurd life)
earlierLifeSites (S (S (S Z))) act seen life = case seen of Refl => Left Refl
earlierLifeSites (S (S (S (S Z)))) act seen life = case seen of Refl => void (absurd life)
earlierLifeSites (S (S (S (S (S Z))))) act seen life = case seen of Refl => Left Refl
earlierLifeSites (S (S (S (S (S (S Z)))))) act seen life = case seen of Refl => Right (Refl, Refl)
earlierLifeSites (S (S (S (S (S (S (S later))))))) act seen life = case seen of Refl impossible

||| The full shape of the frozen child field on the earlier branch.
||| Independence from order is not vacuity: current lookup here really can
||| find a generated supported child, and Child1 has its own actual Begin.
export
0 earlierChildPlacementClause : (order : List Nat) -> (n, parent : Nat) -> Elem n order ->
  (fiber : Fiber Nat Bool (\k => Unit) Unit String) ->
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    @{fst fixtureDictionaries} n (registry earlierChildBranchEnd) = Just fiber ->
  fiberParent fiber = ChildOf parent ->
  (comp : Component Bool (\k => Unit) Unit String ** birth : LocatedGeneratedRegistration n parent comp earlierChildBranch **
    (lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
      @{fst fixtureDictionaries} n (registry (registrationBefore birth)) = Nothing,
     (act : Action Nat Bool (\k => Unit) Unit String) -> (life : LocatedActionOccurrence act earlierChildBranch) ->
     isLifecycleAction act = True -> actionOwner act = n -> LT (registrationOrdinal birth) (locatedActionOrdinal life)))
earlierChildPlacementClause order n parent inOrder fiber found declared = case earlierChildSources n parent fiber found declared of
  Left (nameExact, parentExact) => replace {p = \x => childClaim x parent} (sym nameExact)
    (replace {p = childClaim 1} (sym parentExact) (anchorComponent True ** fst earlierLocatedChildren ** (Refl, childOneLife)))
  Right (nameExact, parentExact) => replace {p = \x => childClaim x parent} (sym nameExact)
    (replace {p = childClaim 2} (sym parentExact) (anchorComponent False ** snd earlierLocatedChildren ** (Refl, childTwoLife)))
  where
    0 childClaim : Nat -> Nat -> Type
    childClaim wanted ancestor =
      (comp : Component Bool (\k => Unit) Unit String ** birth : LocatedGeneratedRegistration wanted ancestor comp earlierChildBranch **
        (lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
          @{fst fixtureDictionaries} wanted (registry (registrationBefore birth)) = Nothing,
         (act : Action Nat Bool (\k => Unit) Unit String) -> (life : LocatedActionOccurrence act earlierChildBranch) ->
         isLifecycleAction act = True -> actionOwner act = wanted -> LT (registrationOrdinal birth) (locatedActionOrdinal life)))
    0 childOneLife : (act : Action Nat Bool (\k => Unit) Unit String) -> (life : LocatedActionOccurrence act earlierChildBranch) ->
      isLifecycleAction act = True -> actionOwner act = 1 -> LT (registrationOrdinal (fst earlierLocatedChildren)) (locatedActionOrdinal life)
    childOneLife act life active owner = case earlierLifeSites (locatedActionOrdinal life) act (locatedWordSlot life) active of
      Left zero => absurd (trans (sym zero) owner)
      Right (_, atSix) => replace {p = LT (registrationOrdinal (fst earlierLocatedChildren))} (sym atSix)
        (LTESucc (LTESucc (LTESucc LTEZero)))
    0 childTwoLife : (act : Action Nat Bool (\k => Unit) Unit String) -> (life : LocatedActionOccurrence act earlierChildBranch) ->
      isLifecycleAction act = True -> actionOwner act = 2 -> LT (registrationOrdinal (snd earlierLocatedChildren)) (locatedActionOrdinal life)
    childTwoLife act life active owner = case earlierLifeSites (locatedActionOrdinal life) act (locatedWordSlot life) active of
      Left zero => absurd (trans (sym zero) owner)
      Right (one, _) => absurd (trans (sym one) owner)

||| Exercise the real child-field premise and real own lifecycle on the
||| earlier branch. In contrast with the main A-last certificate, this
||| lookup is present, generated AND supported (and not merely seeded).
export
0 earlierChildNonvacuous : (fiber : Fiber Nat Bool (\key => Unit) Unit String **
  (lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit} @{fst fixtureDictionaries}
     1 (registry earlierChildBranchEnd) = Just fiber,
   fiberParent fiber = ChildOf 0,
   isSupported {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
     @{fst fixtureDictionaries} @{snd fixtureDictionaries} 1 earlierChildBranchEnd = True,
   (comp : Component Bool (\key => Unit) Unit String ** birth : LocatedGeneratedRegistration 1 0 comp earlierChildBranch **
    own : LocatedActionOccurrence (LBegin 1) earlierChildBranch **
     (lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit} @{fst fixtureDictionaries}
        1 (registry (registrationBefore birth)) = Nothing,
      LT (registrationOrdinal birth) (locatedActionOrdinal own)))))
earlierChildNonvacuous = case earlierChildPlacementClause [1,2] 1 0 Here current Refl Refl of
  (comp ** birth ** (fresh, owns)) => (current ** (Refl, Refl, Refl, (comp ** birth ** life ** (fresh, owns (LBegin 1) life Refl Refl))))
  where
    current : Fiber Nat Bool (\key => Unit) Unit String
    current = setFiberLifecycle (freshFiber (anchorComponent True) (ChildOf 0)) (Reloading [] id EmptyView)
    0 life : LocatedActionOccurrence (LBegin 1) earlierChildBranch
    life = MkLocatedActionOccurrence (registeredState 6) earlierChildBranchEnd
      (MoreTransitions (registeredEdge 0) (MoreTransitions (registeredEdge 1) (MoreTransitions (registeredEdge 2)
        (MoreTransitions (registeredEdge 3) (MoreTransitions (registeredEdge 4) (MoreTransitions (registeredEdge 5) NoTransitions))))))
      earlierChildBegins NoTransitions Refl Refl
