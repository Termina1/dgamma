module DGamma.R220BATrajectory

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213ProvisionSource
import DGamma.R213TwoProvisionPlan
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality
import Data.Fin
import DGamma.R213TwoProvisionBlocks
import DGamma.R214PairRuntime
import Data.Nat

%default total
%unbound_implicits off

||| Native BA trajectory only; no output/input/endpoint correspondence is claimed here.
||| The prefix is literally the R213 prefix. Both physical episodes use the
||| original Begin, activation core and release/forced-root tail schema.
public export
0 r220BAPlan : (last : SystemState Nat ToyKey ToyValue ToyRuntime String **
  LicensedActions r174ProvisionProtocol (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (r213PairCut 0) last)
r220BAPlan = (cut 18 ** licensedAppend r213PairPrefix (licensedAppend first second))
  where
    insert : Nat -> Fiber Nat ToyKey ToyValue ToyRuntime String ->
      Registry Nat ToyKey ToyValue ToyRuntime String -> Registry Nat ToyKey ToyValue ToyRuntime String
    insert actor fiber fibers = case setFresh @{the (DecEq Nat) %search} actor fiber fibers of
      Nothing => fibers
      Just applied => coeffectAfter applied
    edit : Nat -> Fiber Nat ToyKey ToyValue ToyRuntime String ->
      Registry Nat ToyKey ToyValue ToyRuntime String -> Registry Nat ToyKey ToyValue ToyRuntime String
    edit = replaceBinding @{the (DecEq Nat) %search}
    erase : Nat -> Registry Nat ToyKey ToyValue ToyRuntime String -> Registry Nat ToyKey ToyValue ToyRuntime String
    erase = deleteBinding @{the (DecEq Nat) %search}
    root : Fiber Nat ToyKey ToyValue ToyRuntime String
    root = freshFiber r174ProvisionParent Root
    begun : Fiber Nat ToyKey ToyValue ToyRuntime String
    begun = setFiberLifecycle root (Reloading [r174ProvisionParentStep] id EmptyView)
    finished : Fiber Nat ToyKey ToyValue ToyRuntime String
    finished = setFiberRuntime root
      (restrictOwnedPreservingOrder @{the (DecEq ToyKey) %search} toyEmptySpec emptyContext)
      (Active (pushLocalUndo @{the (DecEq ToyKey) %search} toyEmptySpec id id) EmptyView)
    episode : (owner, child, forced : Nat) -> Registry Nat ToyKey ToyValue ToyRuntime String ->
      Nat -> Registry Nat ToyKey ToyValue ToyRuntime String
    episode owner child forced source position = choose position
      where
        childFiber : Fiber Nat ToyKey ToyValue ToyRuntime String
        childFiber = freshFiber providerComponent (ChildOf owner)
        forcedFiber : Fiber Nat ToyKey ToyValue ToyRuntime String
        forcedFiber = freshFiber providerComponent Root
        opening : Registry Nat ToyKey ToyValue ToyRuntime String
        opening = edit owner begun source
        born : Registry Nat ToyKey ToyValue ToyRuntime String
        born = insert child childFiber opening
        retiring : Registry Nat ToyKey ToyValue ToyRuntime String
        retiring = edit child (retireFiber childFiber) born
        active : Registry Nat ToyKey ToyValue ToyRuntime String
        active = edit owner finished retiring
        released : Registry Nat ToyKey ToyValue ToyRuntime String
        released = erase child active
        laterRoot : Registry Nat ToyKey ToyValue ToyRuntime String
        laterRoot = insert forced forcedFiber released
        laterRetire : Registry Nat ToyKey ToyValue ToyRuntime String
        laterRetire = edit forced (retireFiber forcedFiber) laterRoot
        choose : Nat -> Registry Nat ToyKey ToyValue ToyRuntime String
        choose 0 = source
        choose 1 = opening
        choose 2 = born
        choose 3 = retiring
        choose 4 = active
        choose 5 = released
        choose 6 = laterRoot
        choose 7 = laterRetire
        choose _ = erase forced laterRetire
    cut : Nat -> SystemState Nat ToyKey ToyValue ToyRuntime String
    cut 0 = r213PairCut 0
    cut 1 = r213PairCut 1
    cut (S (S offset)) = MkSystemState (MkToyRuntime False False)
      (if offset <= 8 then episode 0 1 6 (registry (r213PairCut 2)) offset
       else episode 4 5 2 (episode 0 1 6 (registry (r213PairCut 2)) 8) (minus offset 8))
    0 first : LicensedActions r174ProvisionProtocol (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
      (cut 2) (cut 10)
    first = licensedAppend
      (LicensedHead {next = cut 3} (LBegin 0) LBeginTag Refl () LicensedEnd)
      (licensedAppend
        (LicensedHead {next = cut 4} (OInsert 1 (ChildOf 0) providerComponent) OInsertTag Refl
          (r213YieldAt 0 (cut 3) Refl)
          (LicensedHead {next = cut 5} (ORetire 1) ORetireTag Refl ()
            (LicensedHead {next = cut 6} (LAdvance 0) LFinishTag Refl ()
              (LicensedHead {next = cut 7} (ORemove 1) ORemoveTag Refl () LicensedEnd))))
        (LicensedHead {next = cut 8} (OInsert 6 Root providerComponent) OInsertTag Refl (1 ** Refl)
          (LicensedHead {next = cut 9} (ORetire 6) ORetireTag Refl ()
            (LicensedHead {next = cut 10} (ORemove 6) ORemoveTag Refl () LicensedEnd))))
    0 second : LicensedActions r174ProvisionProtocol (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
      (cut 10) (cut 18)
    second = licensedAppend
      (LicensedHead {next = cut 11} (LBegin 4) LBeginTag Refl () LicensedEnd)
      (licensedAppend
        (LicensedHead {next = cut 12} (OInsert 5 (ChildOf 4) providerComponent) OInsertTag Refl
          (r213YieldAt 4 (cut 11) Refl)
          (LicensedHead {next = cut 13} (ORetire 5) ORetireTag Refl ()
            (LicensedHead {next = cut 14} (LAdvance 4) LFinishTag Refl ()
              (LicensedHead {next = cut 15} (ORemove 5) ORemoveTag Refl () LicensedEnd))))
        (LicensedHead {next = cut 16} (OInsert 2 Root providerComponent) OInsertTag Refl (1 ** Refl)
          (LicensedHead {next = cut 17} (ORetire 2) ORetireTag Refl ()
            (LicensedHead {next = cut 18} (ORemove 2) ORemoveTag Refl () LicensedEnd))))

||| Keep the initial actors, their children, and every other name fixed.
||| The two forced provision roots alone exchange raw names in BA origin order.
public export
0 r220NameSwap : NameBijection Nat
r220NameSwap = MkNameBijection swap swap inverse inverse
  where
    swap : Nat -> Nat
    swap 2 = 6
    swap 6 = 2
    swap n = n

    0 inverse : (n : Nat) -> swap (swap n) = n
    inverse 0 = Refl
    inverse 1 = Refl
    inverse 2 = Refl
    inverse 3 = Refl
    inverse 4 = Refl
    inverse 5 = Refl
    inverse 6 = Refl
    inverse (S (S (S (S (S (S (S n))))))) = Refl

||| Same physical permutation in each direction: prefix and infinite suffix
||| fixed, [2,10) and [10,18) exchanged without reversing either interval.
public export
0 r220PositionSwap : NameBijection Nat
r220PositionSwap = MkNameBijection swap swap inverse inverse
  where
    swap : Nat -> Nat
    swap 2 = 10
    swap 3 = 11
    swap 4 = 12
    swap 5 = 13
    swap 6 = 14
    swap 7 = 15
    swap 8 = 16
    swap 9 = 17
    swap 10 = 2
    swap 11 = 3
    swap 12 = 4
    swap 13 = 5
    swap 14 = 6
    swap 15 = 7
    swap 16 = 8
    swap 17 = 9
    swap n = n

    0 inverse : (n : Nat) -> swap (swap n) = n
    inverse 0 = Refl
    inverse 1 = Refl
    inverse 2 = Refl
    inverse 3 = Refl
    inverse 4 = Refl
    inverse 5 = Refl
    inverse 6 = Refl
    inverse 7 = Refl
    inverse 8 = Refl
    inverse 9 = Refl
    inverse 10 = Refl
    inverse 11 = Refl
    inverse 12 = Refl
    inverse 13 = Refl
    inverse 14 = Refl
    inverse 15 = Refl
    inverse 16 = Refl
    inverse 17 = Refl
    inverse (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S n)))))))))))))))))) = Refl

||| A finite *physical* slot of a real trace yields its dependent prefix,
||| edge, and suffix, with the ordinal of that prefix proved equal to the slot.
public export
0 r220Locate : {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  (trace : Transitions first last) -> (pos : Fin (transitionCount trace)) ->
  (label : Action Nat ToyKey ToyValue ToyRuntime String **
    occurrence : LocatedActionOccurrence label trace ** locatedActionOrdinal occurrence = finToNat pos)
r220Locate NoTransitions pos = absurd pos
r220Locate (MoreTransitions step tail) FZ =
  (transitionAction step ** MkLocatedActionOccurrence _ _ NoTransitions step tail Refl Refl ** Refl)
r220Locate (MoreTransitions step tail) (FS pos) =
  case r220Locate tail pos of
    (label ** MkLocatedActionOccurrence before after front selected back same decomposition ** at) =>
      (label ** MkLocatedActionOccurrence before after (MoreTransitions step front) selected back same
        (cong (MoreTransitions step) decomposition) ** cong S at)

||| Keep the two originally selected, genuinely attached R214 episodes on
||| the exact AB trace. Here the block gap is actually empty, and independence
||| is the sealed original-pair witness (freshly eligible in R220b).
public export
0 r220OriginalSelected :
  (BlockBefore Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (licensedTrace r213PairPlan) 4 0 r213PairLeftBlock r213PairRightBlock,
   TraceIndependent Nat ToyKey ToyRuntime String ToyValue (the (DecEq ToyKey) %search)
     (licensedTrace r213PairPlan),
   (transitionCount (traceBeforeBlock r213PairLeftBlock) = 2,
    transitionCount (traceBeforeBlock r213PairRightBlock) = 10,
    transitionCount (licensedTrace r213PairPrefix) = 2,
    transitionCount (blockBody r213PairLeftBlock) = 7,
    transitionCount (blockBody r213PairRightBlock) = 7))
r220OriginalSelected = (MkBlockBefore NoTransitions Refl, r214PairIndependent, (Refl, Refl, Refl, Refl, Refl))


||| Exact arithmetic and off-band fixation of physical positions; this finite
||| fixture does not assert an equation for general block lengths.
public export
0 r220PositionLaw :
  ((offset : Nat) -> LT offset 8 ->
    (renameForward r220PositionSwap (2 + offset) = 10 + offset,
     renameForward r220PositionSwap (10 + offset) = 2 + offset),
   (renameForward r220PositionSwap 0 = 0, renameForward r220PositionSwap 1 = 1),
   (n : Nat) -> renameForward r220PositionSwap (18 + n) = 18 + n)
r220PositionLaw = (inside, (Refl, Refl), outside)
  where
    0 noBound : (n : Nat) -> LTE (S n) 0 -> Void
    noBound n LTEZero impossible

    0 inside : (offset : Nat) -> LT offset 8 ->
      (renameForward r220PositionSwap (2 + offset) = 10 + offset,
       renameForward r220PositionSwap (10 + offset) = 2 + offset)
    inside 0 _ = (Refl, Refl)
    inside 1 _ = (Refl, Refl)
    inside 2 _ = (Refl, Refl)
    inside 3 _ = (Refl, Refl)
    inside 4 _ = (Refl, Refl)
    inside 5 _ = (Refl, Refl)
    inside 6 _ = (Refl, Refl)
    inside 7 _ = (Refl, Refl)
    inside (S (S (S (S (S (S (S (S n)))))))) (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc impossibleBound)))))))) = absurd (noBound n impossibleBound)

    0 outside : (n : Nat) -> renameForward r220PositionSwap (18 + n) = 18 + n
    outside n = Refl

||| Transport all raw-name positions of an action with this one bijection;
||| the component and the distinction between root and generated insert stay.
public export
0 r220RenameAction : Action Nat ToyKey ToyValue ToyRuntime String ->
  Action Nat ToyKey ToyValue ToyRuntime String
r220RenameAction (OInsert n Root c) = OInsert (renameForward r220NameSwap n) Root c
r220RenameAction (OInsert n (ChildOf p) c) =
  OInsert (renameForward r220NameSwap n) (ChildOf (renameForward r220NameSwap p)) c
r220RenameAction (ORetire n) = ORetire (renameForward r220NameSwap n)
r220RenameAction (ORemove n) = ORemove (renameForward r220NameSwap n)
r220RenameAction (LBegin n) = LBegin (renameForward r220NameSwap n)
r220RenameAction (LAdvance n) = LAdvance (renameForward r220NameSwap n)
r220RenameAction (LDivert n) = LDivert (renameForward r220NameSwap n)
r220RenameAction (LLeave n) = LLeave (renameForward r220NameSwap n)
r220RenameAction (LUnload n) = LUnload (renameForward r220NameSwap n)

||| Both returned locations are exact positions in the two actual native
||| traces. Forward and backward rename the very same edge labels and tags.
public export
0 r220PhysicalPair : (originalSlot : Nat) -> Type
r220PhysicalPair originalSlot =
  (abLabel : Action Nat ToyKey ToyValue ToyRuntime String **
   baLabel : Action Nat ToyKey ToyValue ToyRuntime String **
   source : LocatedActionOccurrence abLabel (licensedTrace r213PairPlan) **
   target : LocatedActionOccurrence baLabel (licensedTrace (snd r220BAPlan)) **
   (locatedActionOrdinal source = originalSlot,
    locatedActionOrdinal target = renameForward r220PositionSwap originalSlot,
    renameBackward r220PositionSwap (locatedActionOrdinal target) = locatedActionOrdinal source,
    r220RenameAction abLabel = baLabel, r220RenameAction baLabel = abLabel,
    transitionTag (locatedTransition source) = transitionTag (locatedTransition target)))

||| The physical prefix of BA before slot two is literally R213's existing
||| prefix, including its endpoint index and *not* merely its action word.
public export
0 r220CommonPrefix :
  the (cut : SystemState Nat ToyKey ToyValue ToyRuntime String ** Transitions (r213PairCut 0) cut)
    (actionBeforeState (fst (snd (r220Locate (licensedTrace (snd r220BAPlan)) (FS (FS FZ))))) **
     beforeActionOccurrence (fst (snd (r220Locate (licensedTrace (snd r220BAPlan)) (FS (FS FZ)))))) =
  (r213PairCut 2 ** licensedTrace r213PairPrefix)
r220CommonPrefix = Refl

||| Compare every row of the actual AB/BA endpoint projections, not just
||| the number of registered names. Present roots own empty tables; all other
||| rows are absent, including both transported forced-root names.
public export
0 r220EndpointTables : (n : Nat) -> (k : ToyKey) ->
  lookupBinding {key = ToyKey} {value = ToyValue} k
    (effectTables (projectEffectState @{the (DecEq Nat) %search} (r213PairCut 18)) n) =
  lookupBinding {key = ToyKey} {value = ToyValue} k
    (effectTables (projectEffectState @{the (DecEq Nat) %search} (fst r220BAPlan))
      (renameForward r220NameSwap n))
r220EndpointTables 0 k = Refl
r220EndpointTables 1 k = Refl
r220EndpointTables 2 k = Refl
r220EndpointTables 3 k = Refl
r220EndpointTables 4 k = Refl
r220EndpointTables 5 k = Refl
r220EndpointTables 6 k = Refl
r220EndpointTables (S (S (S (S (S (S (S n))))))) k = Refl

||| The two actual reached roots are active with related accumulators and
||| equal empty views; every other lookup is absent under the very same map.
public export
0 r220EndpointControls : (n : Nat) -> MaybeFiberRelatedBy
  {name = Nat} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String} r220NameSwap
  (lookupFiber @{the (DecEq Nat) %search} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String} n (registry (r213PairCut 18)))
  (lookupFiber @{the (DecEq Nat) %search} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String} (renameForward r220NameSwap n) (registry (fst r220BAPlan)))
r220EndpointControls 0 = RenamedPresent (RenamedFibers Root Root False False _ _ _ _ RootsRelated Refl
  (RenamedActive {error = String} (\input => MkLocalStateRuntimeRelated Refl Refl) Refl))
r220EndpointControls 1 = RenamedAbsent
r220EndpointControls 2 = RenamedAbsent
r220EndpointControls 3 = RenamedAbsent
r220EndpointControls 4 = RenamedPresent (RenamedFibers Root Root False False _ _ _ _ RootsRelated Refl
  (RenamedActive {error = String} (\input => MkLocalStateRuntimeRelated Refl Refl) Refl))
r220EndpointControls 5 = RenamedAbsent
r220EndpointControls 6 = RenamedAbsent
r220EndpointControls (S (S (S (S (S (S (S n))))))) = RenamedAbsent

||| AB and BA end in equivalent runtime states under the same 6↔2 bijection
||| as the macro (including all pointwise table and current-control clauses).
public export
0 r220RenamedEndpoint : SystemEquivalentByRenaming Nat ToyKey ToyRuntime String ToyValue
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r220NameSwap
  (r213PairCut 18) (fst r220BAPlan)
r220RenamedEndpoint = MkSystemEquivalentByRenaming Refl r220EndpointTables r220EndpointControls

||| At each pair of physical positions either BOTH steps are internal, or
||| both are native root steps with literally equal labels. No name map here.
public export
0 r220ExternalCells : {l0, l1, r0, r1 : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  (left : Transitions l0 l1) -> (right : Transitions r0 r1) -> Type
r220ExternalCells NoTransitions NoTransitions = Unit
r220ExternalCells (MoreTransitions l ls) (MoreTransitions r rs) =
  (Either ((RootOrchestrationStep (the (DecEq Nat) %search) l -> Void),
           (RootOrchestrationStep (the (DecEq Nat) %search) r -> Void))
          (RootOrchestrationStep (the (DecEq Nat) %search) l,
           RootOrchestrationStep (the (DecEq Nat) %search) r,
           transitionAction l = transitionAction r),
   r220ExternalCells ls rs)
r220ExternalCells _ _ = Void

||| Consume the whole native indexed paths. The two skip constructors still
||| require each separately proved nonroot edge at its own before-state.
public export
0 r220ExternalFold : {l0, l1, r0, r1 : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  (left : Transitions l0 l1) -> (right : Transitions r0 r1) ->
  r220ExternalCells left right -> SameExternalOrchestration (the (DecEq Nat) %search) left right
r220ExternalFold NoTransitions NoTransitions () = SameExternalOrchestrationEnd
r220ExternalFold NoTransitions (MoreTransitions _ _) cells = absurd cells
r220ExternalFold (MoreTransitions _ _) NoTransitions cells = absurd cells
r220ExternalFold (MoreTransitions l ls) (MoreTransitions r rs) cells =
  case the (Either ((RootOrchestrationStep (the (DecEq Nat) %search) l -> Void),
                    (RootOrchestrationStep (the (DecEq Nat) %search) r -> Void))
                   (RootOrchestrationStep (the (DecEq Nat) %search) l,
                    RootOrchestrationStep (the (DecEq Nat) %search) r,
                    transitionAction l = transitionAction r),
            r220ExternalCells ls rs) cells of
    (Left (noL, noR), tail) =>
      SkipLeftInternal l ls noL (SkipRightInternal r rs noR (r220ExternalFold ls rs tail))
    (Right (isL, isR, same), tail) =>
      MatchExternalInput (transitionAction l) l ls isL r rs isR Refl (sym same)
        (r220ExternalFold ls rs tail)


||| Native pairwise classification of all eighteen actual physical steps.
||| Retire/remove root status is read at the corresponding actual before cut.
public export
0 r220LiteralRootCells : r220ExternalCells
  (licensedTrace r213PairPlan) (licensedTrace (snd r220BAPlan))
r220LiteralRootCells =
  (Right (RootInsertStep Refl, RootInsertStep Refl, Refl),
  (Right (RootInsertStep Refl, RootInsertStep Refl, Refl),
  (Left (notLifeRoot _ Refl, notLifeRoot _ Refl),
  (Left (notChildInsertRoot _ {child = 5} {owner = 4} Refl, notChildInsertRoot _ {child = 1} {owner = 0} Refl),
  (Left (notRetiringChildRoot _ {child = 5} {owner = 4} Refl Refl, notRetiringChildRoot _ {child = 1} {owner = 0} Refl Refl),
  (Left (notLifeRoot _ Refl, notLifeRoot _ Refl),
  (Left (notRemovingChildRoot _ {child = 5} {owner = 4} Refl Refl, notRemovingChildRoot _ {child = 1} {owner = 0} Refl Refl),
  (Right (RootInsertStep Refl, RootInsertStep Refl, Refl),
  (Right (RootRetireStep {n = 6} (freshFiber providerComponent Root) Refl Refl Refl, RootRetireStep {n = 6} (freshFiber providerComponent Root) Refl Refl Refl, Refl),
  (Right (RootRemoveStep {n = 6} (retireFiber (freshFiber providerComponent Root)) Refl Refl Refl, RootRemoveStep {n = 6} (retireFiber (freshFiber providerComponent Root)) Refl Refl Refl, Refl),
  (Left (notLifeRoot _ Refl, notLifeRoot _ Refl),
  (Left (notChildInsertRoot _ {child = 1} {owner = 0} Refl, notChildInsertRoot _ {child = 5} {owner = 4} Refl),
  (Left (notRetiringChildRoot _ {child = 1} {owner = 0} Refl Refl, notRetiringChildRoot _ {child = 5} {owner = 4} Refl Refl),
  (Left (notLifeRoot _ Refl, notLifeRoot _ Refl),
  (Left (notRemovingChildRoot _ {child = 1} {owner = 0} Refl Refl, notRemovingChildRoot _ {child = 5} {owner = 4} Refl Refl),
  (Right (RootInsertStep Refl, RootInsertStep Refl, Refl),
  (Right (RootRetireStep {n = 2} (freshFiber providerComponent Root) Refl Refl Refl, RootRetireStep {n = 2} (freshFiber providerComponent Root) Refl Refl Refl, Refl),
  (Right (RootRemoveStep {n = 2} (retireFiber (freshFiber providerComponent Root)) Refl Refl Refl, RootRemoveStep {n = 2} (retireFiber (freshFiber providerComponent Root)) Refl Refl Refl, Refl),
  ()))))))))))))))))))
  where
    0 justSame : {a : Type} -> {x, y : a} -> Just x = Just y -> x = y
    justSame Refl = Refl

    0 notLifeRoot : {before, after : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
      (step : Transition before after) -> isLifecycleAction (transitionAction step) = True ->
      RootOrchestrationStep (the (DecEq Nat) %search) step -> Void
    notLifeRoot step act (RootInsertStep root) =
      case trans (sym (cong isLifecycleAction root)) act of Refl impossible
    notLifeRoot step act (RootRetireStep fiber seen parent root) =
      case trans (sym (cong isLifecycleAction root)) act of Refl impossible
    notLifeRoot step act (RootRemoveStep fiber seen parent root) =
      case trans (sym (cong isLifecycleAction root)) act of Refl impossible

    0 notChildInsertRoot : {before, after : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
      (step : Transition before after) -> {child, owner : Nat} ->
      transitionAction step = OInsert child (ChildOf owner) providerComponent ->
      RootOrchestrationStep (the (DecEq Nat) %search) step -> Void
    notChildInsertRoot step act (RootInsertStep root) = case trans (sym act) root of Refl impossible
    notChildInsertRoot step act (RootRetireStep fiber seen parent root) = case trans (sym act) root of Refl impossible
    notChildInsertRoot step act (RootRemoveStep fiber seen parent root) = case trans (sym act) root of Refl impossible

    0 notRetiringChildRoot : {before, after : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
      (step : Transition before after) -> {child, owner : Nat} ->
      transitionAction step = ORetire child ->
      lookupFiber @{the (DecEq Nat) %search} child (registry before) =
        Just (freshFiber providerComponent (ChildOf owner)) ->
      RootOrchestrationStep (the (DecEq Nat) %search) step -> Void
    notRetiringChildRoot step act childFound (RootInsertStep root) = case trans (sym act) root of Refl impossible
    notRetiringChildRoot step act childFound (RootRemoveStep fiber seen parent root) = case trans (sym act) root of Refl impossible
    notRetiringChildRoot step act childFound (RootRetireStep fiber seen parent root) =
      case trans (sym act) root of
        Refl => case trans (cong fiberParent (justSame (trans (sym childFound) seen))) parent of Refl impossible

    0 notRemovingChildRoot : {before, after : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
      (step : Transition before after) -> {child, owner : Nat} ->
      transitionAction step = ORemove child ->
      lookupFiber @{the (DecEq Nat) %search} child (registry before) =
        Just (retireFiber (freshFiber providerComponent (ChildOf owner))) ->
      RootOrchestrationStep (the (DecEq Nat) %search) step -> Void
    notRemovingChildRoot step act childFound (RootInsertStep root) = case trans (sym act) root of Refl impossible
    notRemovingChildRoot step act childFound (RootRetireStep fiber seen parent root) = case trans (sym act) root of Refl impossible
    notRemovingChildRoot step act childFound (RootRemoveStep fiber seen parent root) =
      case trans (sym act) root of
        Refl => case trans (cong fiberParent (justSame (trans (sym childFound) seen))) parent of Refl impossible

||| The actual AB and BA inputs are literally shared, including both forced
||| root names at their original external positions (no alpha-renaming here).
public export
0 r220LiteralSameInputs : SameExternalOrchestration (the (DecEq Nat) %search)
  (licensedTrace r213PairPlan) (licensedTrace (snd r220BAPlan))
r220LiteralSameInputs = r220ExternalFold
  (licensedTrace r213PairPlan) (licensedTrace (snd r220BAPlan)) r220LiteralRootCells

||| Alignment and future child-retirement discipline are produced by the
||| actual returned BA spine, not borrowed from the original AB schedule.
public export
0 r220ReachedDiscipline :
  (AlignedTransitions Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (licensedTrace (snd r220BAPlan)),
   RegistrationDiscipline r174ProvisionProtocol (the (DecEq Nat) %search) (licensedTrace (snd r220BAPlan)),
   RegistrationProvenance r174ProvisionProtocol (the (DecEq Nat) %search) (licensedTrace (snd r220BAPlan)))
r220ReachedDiscipline = (licensedAlignment (snd r220BAPlan),
  checkedLicensedDiscipline (snd r220BAPlan) Refl,
  licensedProvenance (snd r220BAPlan))

||| Read only the payload at a physical Fin index; the separate witness
||| connects this small computable projection to a dependent native edge.
public export
0 r220ProjectedEdge : {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  (trace : Transitions first last) -> Fin (transitionCount trace) ->
  (Action Nat ToyKey ToyValue ToyRuntime String, RuleTag)
r220ProjectedEdge NoTransitions pos = absurd pos
r220ProjectedEdge (MoreTransitions head tail) FZ = (transitionAction head, transitionTag head)
r220ProjectedEdge (MoreTransitions head tail) (FS pos) = r220ProjectedEdge tail pos

||| Package the actual physical occurrence and the fast scalar read of that
||| same finite slot. The payload witness is producer-owned along the spine.
public export
0 r220LocatePayload : {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  (trace : Transitions first last) -> (pos : Fin (transitionCount trace)) ->
  (label : Action Nat ToyKey ToyValue ToyRuntime String **
    occurrence : LocatedActionOccurrence label trace **
    (locatedActionOrdinal occurrence = finToNat pos,
     (label, transitionTag (locatedTransition occurrence)) = r220ProjectedEdge trace pos))
r220LocatePayload NoTransitions pos = absurd pos
r220LocatePayload (MoreTransitions head tail) FZ =
  (transitionAction head ** MkLocatedActionOccurrence _ _ NoTransitions head tail Refl Refl ** (Refl, Refl))
r220LocatePayload (MoreTransitions head tail) (FS pos) = case r220LocatePayload tail pos of
  (label ** MkLocatedActionOccurrence before after front selected back same decomposition ** (offset, payload)) =>
    (label ** MkLocatedActionOccurrence before after (MoreTransitions head front) selected back same
      (cong (MoreTransitions head) decomposition) ** (cong S offset, payload))


||| Select actual native occurrences on both sides. Producer-owned payload
||| observations separate the scalar checks from indexed proof conversion.
public export
0 r220PairAt : (p : Fin 18) -> r220PhysicalPair (finToNat p)
r220PairAt = select
  where
    0 fuse : (p, q : Fin 18) ->
      finToNat q = renameForward r220PositionSwap (finToNat p) ->
      r220RenameAction (fst (r220ProjectedEdge (licensedTrace r213PairPlan) p)) =
        fst (r220ProjectedEdge (licensedTrace (snd r220BAPlan)) q) ->
      r220RenameAction (fst (r220ProjectedEdge (licensedTrace (snd r220BAPlan)) q)) =
        fst (r220ProjectedEdge (licensedTrace r213PairPlan) p) ->
      snd (r220ProjectedEdge (licensedTrace r213PairPlan) p) =
        snd (r220ProjectedEdge (licensedTrace (snd r220BAPlan)) q) ->
      r220PhysicalPair (finToNat p)
    fuse p q mapped act back tags = case r220LocatePayload (licensedTrace r213PairPlan) p of
      (a ** source ** (sourceAt, srcRead)) => case r220LocatePayload (licensedTrace (snd r220BAPlan)) q of
        (b ** target ** (targetAt, dstRead)) =>
          (a ** b ** source ** target **
            (sourceAt, trans targetAt mapped,
             trans (cong (renameBackward r220PositionSwap) (trans targetAt mapped))
               (trans (renameLeftInverse r220PositionSwap (finToNat p)) (sym sourceAt)),
             trans (cong (r220RenameAction . fst) srcRead) (trans act (sym (cong fst dstRead))),
             trans (cong (r220RenameAction . fst) dstRead) (trans back (sym (cong fst srcRead))),
             trans (cong snd srcRead) (trans tags (sym (cong snd dstRead)))))

    0 select : (p : Fin 18) -> r220PhysicalPair (finToNat p)
    select FZ = fuse FZ FZ Refl Refl Refl Refl
    select (FS FZ) = fuse (FS FZ) (FS FZ) Refl Refl Refl Refl
    select (FS (FS FZ)) = fuse (FS (FS FZ)) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) Refl Refl Refl Refl
    select (FS (FS (FS FZ))) = fuse (FS (FS (FS FZ))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) Refl Refl Refl Refl
    select (FS (FS (FS (FS FZ)))) = fuse (FS (FS (FS (FS FZ)))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) Refl Refl Refl Refl
    select (FS (FS (FS (FS (FS FZ))))) = fuse (FS (FS (FS (FS (FS FZ))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))) Refl Refl Refl Refl
    select (FS (FS (FS (FS (FS (FS FZ)))))) = fuse (FS (FS (FS (FS (FS (FS FZ)))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))) Refl Refl Refl Refl
    select (FS (FS (FS (FS (FS (FS (FS FZ))))))) = fuse (FS (FS (FS (FS (FS (FS (FS FZ))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))) Refl Refl Refl Refl
    select (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))) = fuse (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))))) Refl Refl Refl Refl
    select (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) = fuse (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))))) Refl Refl Refl Refl
    select (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) = fuse (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) (FS (FS FZ)) Refl Refl Refl Refl
    select (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) = fuse (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) (FS (FS (FS FZ))) Refl Refl Refl Refl
    select (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) = fuse (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) (FS (FS (FS (FS FZ)))) Refl Refl Refl Refl
    select (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))) = fuse (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))) (FS (FS (FS (FS (FS FZ))))) Refl Refl Refl Refl
    select (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))) = fuse (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))) (FS (FS (FS (FS (FS (FS FZ)))))) Refl Refl Refl Refl
    select (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))) = fuse (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))) (FS (FS (FS (FS (FS (FS (FS FZ))))))) Refl Refl Refl Refl
    select (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))))) = fuse (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))))) (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))) Refl Refl Refl Refl
    select (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))))) = fuse (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) Refl Refl Refl Refl

||| Every native BA slot is represented by the one forward pairing at its
||| exact inverse index. Expose both the existing dependent occurrence pair
||| and the scalar proof that its target coordinate is this requested slot.
||| No reassembly of the physical occurrence proof during serialization.
export
0 r220TargetOrigin : (q : Fin 18) ->
  (r220PhysicalPair (renameBackward r220PositionSwap (finToNat q)),
   renameForward r220PositionSwap (renameBackward r220PositionSwap (finToNat q)) = finToNat q)
r220TargetOrigin q = case preimage q of
  (p ** exact) =>
    (replace {p = r220PhysicalPair} exact (r220PairAt p),
     renameRightInverse r220PositionSwap (finToNat q))
  where
    0 preimage : (q : Fin 18) -> (p : Fin 18 ** finToNat p = renameBackward r220PositionSwap (finToNat q))
    preimage FZ = (FZ ** Refl)
    preimage (FS FZ) = ((FS FZ) ** Refl)
    preimage (FS (FS FZ)) = ((FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) ** Refl)
    preimage (FS (FS (FS FZ))) = ((FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) ** Refl)
    preimage (FS (FS (FS (FS FZ)))) = ((FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) ** Refl)
    preimage (FS (FS (FS (FS (FS FZ))))) = ((FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))) ** Refl)
    preimage (FS (FS (FS (FS (FS (FS FZ)))))) = ((FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))) ** Refl)
    preimage (FS (FS (FS (FS (FS (FS (FS FZ))))))) = ((FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))) ** Refl)
    preimage (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))) = ((FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))))) ** Refl)
    preimage (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) = ((FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))))) ** Refl)
    preimage (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) = ((FS (FS FZ)) ** Refl)
    preimage (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) = ((FS (FS (FS FZ))) ** Refl)
    preimage (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) = ((FS (FS (FS (FS FZ)))) ** Refl)
    preimage (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))) = ((FS (FS (FS (FS (FS FZ))))) ** Refl)
    preimage (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))) = ((FS (FS (FS (FS (FS (FS FZ)))))) ** Refl)
    preimage (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))) = ((FS (FS (FS (FS (FS (FS (FS FZ))))))) ** Refl)
    preimage (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))))) = ((FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))) ** Refl)
    preimage (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))))) = ((FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) ** Refl)

||| The name and physical birth position move together, in both directions.
||| This is the macro replay's generation map, not the external input map.
export
0 r220GenerationSwap : RegistrationGenerationBijection Nat
r220GenerationSwap = MkRegistrationGenerationBijection forward backward leftInverse rightInverse
  where
    0 forward : RegistrationGeneration Nat -> RegistrationGeneration Nat
    forward (MkRegistrationGeneration n p) =
      MkRegistrationGeneration (renameForward r220NameSwap n) (renameForward r220PositionSwap p)

    0 backward : RegistrationGeneration Nat -> RegistrationGeneration Nat
    backward (MkRegistrationGeneration n p) =
      MkRegistrationGeneration (renameBackward r220NameSwap n) (renameBackward r220PositionSwap p)

    0 leftInverse : (stamp : RegistrationGeneration Nat) -> backward (forward stamp) = stamp
    leftInverse (MkRegistrationGeneration n p) =
      rewrite renameLeftInverse r220NameSwap n in
      rewrite renameLeftInverse r220PositionSwap p in Refl

    0 rightInverse : (stamp : RegistrationGeneration Nat) -> forward (backward stamp) = stamp
    rightInverse (MkRegistrationGeneration n p) =
      rewrite renameRightInverse r220NameSwap n in
      rewrite renameRightInverse r220PositionSwap p in Refl

||| Births use the *actual* O-Insert location on each side. A source birth
||| paired with a nonbirth is rejected by this family, never ignored.
public export
0 r220BirthLaw : {p : Nat} -> r220PhysicalPair p -> Type
r220BirthLaw (OInsert child parent component ** OInsert moved newParent newComponent ** source ** target ** _) =
  (generationForward r220GenerationSwap (locatedRegistrationGeneration source) = locatedRegistrationGeneration target,
   generationBackward r220GenerationSwap (locatedRegistrationGeneration target) = locatedRegistrationGeneration source)
r220BirthLaw (OInsert child parent component ** _ ** _ ** _ ** _) = Void
r220BirthLaw (_ ** OInsert child parent component ** _ ** _ ** _) = Void
r220BirthLaw (_ ** _ ** _ ** _ ** _) = Unit

||| Birth stamp transport between actual located O-Insert edges of AB and BA.
||| The input is the physical ordinal equation (not a generation equation);
||| the two stamps are computed from the actual typed edges. Parent/label
||| correspondence itself is checked by r220PairAt on each physical cell.
export
0 r220BirthStamp :
  {n : Nat} -> {abParent, baParent : Parent Nat} ->
  {component : Component ToyKey ToyValue ToyRuntime String} ->
  (source : LocatedActionOccurrence (OInsert n abParent component) (licensedTrace r213PairPlan)) ->
  (target : LocatedActionOccurrence (OInsert (renameForward r220NameSwap n) baParent component)
    (licensedTrace (snd r220BAPlan))) ->
  locatedActionOrdinal target = renameForward r220PositionSwap (locatedActionOrdinal source) ->
  (generationForward r220GenerationSwap (locatedRegistrationGeneration source) = locatedRegistrationGeneration target,
   generationBackward r220GenerationSwap (locatedRegistrationGeneration target) = locatedRegistrationGeneration source)
r220BirthStamp {n} source target exact =
  (cong (MkRegistrationGeneration (renameForward r220NameSwap n)) (sym exact),
   trans (cong (\name => MkRegistrationGeneration name (renameBackward r220PositionSwap (locatedActionOrdinal target)))
            (renameLeftInverse r220NameSwap n))
     (cong (MkRegistrationGeneration n)
       (trans (cong (renameBackward r220PositionSwap) exact)
         (renameLeftInverse r220PositionSwap (locatedActionOrdinal source)))))

||| Both literal runs start from the same empty valid state, end well-formed,
||| quiet and healthy, and have successful component-totality scans on their
||| own actual transitions. No target endpoint or condition is supplied.
public export
0 r220ReachedHealth :
  (registryWellFormed @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search} (r213PairCut 0) = True,
   bindings (registry (r213PairCut 0)) = [],
   registryWellFormed @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search} (r213PairCut 18) = True,
   quiet @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search} (r213PairCut 18) = True,
   noFailedFibers (r213PairCut 18) = True,
   registryWellFormed @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search} (fst r220BAPlan) = True,
   quiet @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search} (fst r220BAPlan) = True,
   noFailedFibers (fst r220BAPlan) = True,
   TraceComponentsTotal (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (licensedTrace r213PairPlan),
   TraceComponentsTotal (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (licensedTrace (snd r220BAPlan)))
r220ReachedHealth = (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl,
  extract (licensedTrace r213PairPlan)
    (checkTraceComponentsTotal (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (licensedTrace r213PairPlan)) Refl,
  extract (licensedTrace (snd r220BAPlan))
    (checkTraceComponentsTotal (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (licensedTrace (snd r220BAPlan))) Refl)
  where
    0 extract : {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
      (trace : Transitions first last) ->
      (result : Maybe (TraceComponentsTotal (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) trace)) ->
      isJust result = True -> TraceComponentsTotal (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) trace
    extract trace Nothing passed = case passed of Refl impossible
    extract trace (Just totality) passed = totality
