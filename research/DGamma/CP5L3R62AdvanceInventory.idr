module DGamma.CP5L3R62AdvanceInventory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R61PrefixPlan
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62ForeignAt
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R62SnocForeign
import DGamma.CP5L3R62SnocOwn
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift an owner-produced native append. All actors query the same new
||| stamped letter; the other actors do not incorporate it in their blocks.
public export
0 l3r62AdvanceInventory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {letters : List (L3R61Forward whole)} -> {component : Component key value world error} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  (located : LocatedActionOccurrence (LAdvance actor) whole) ->
  (native : L3R61Capture nameEq keyEq actor located component view step rest undo) ->
  (tag : RuleTag) -> (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) (actionBeforeState located) = Just (tag, actionAfterState located)) ->
  (0 exact : locatedTransition located = Fired nameEq keyEq (LAdvance actor) tag checked) ->
  (0 act : {selected : List (L3R61Forward whole)} -> L3R62ActorAt nameEq keyEq actor whole (beforeActionOccurrence located) selected ->
    (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence located) **
      L3R62ActorAt nameEq keyEq actor whole
        (appendTransitions (beforeActionOccurrence located) (MoreTransitions (locatedTransition located) NoTransitions))
        (selected ++ [MkL3R61Forward nameEq keyEq actor component view step rest located undo native stamp]))) ->
  L3R62Inventory nameEq keyEq whole (beforeActionOccurrence located) letters ->
  (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence located) **
    L3R62Inventory nameEq keyEq whole
      (appendTransitions (beforeActionOccurrence located) (MoreTransitions (locatedTransition located) NoTransitions))
      (letters ++ [MkL3R61Forward nameEq keyEq actor component view step rest located undo native stamp]))
l3r62AdvanceInventory nameEq keyEq actor {first} {last} {whole} {letters} {component} {view} {step} {rest} {undo}
    located native tag checked exact act previous =
  case actorInventory previous actor of
    (selected ** complement ** (partitioned, observed)) => case act observed of
      (stamp ** advanced) => (stamp ** MkL3R62Inventory
        (L3R61PrefixAdvance nameEq keyEq whole (label stamp) Refl (prefixPlan previous)) (readNext stamp partitioned advanced))
  where
    0 label : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence located) -> L3R61Forward whole
    label stamp = MkL3R61Forward nameEq keyEq actor component view step rest located undo native stamp

    0 next : Transitions first (actionAfterState located)
    next = appendTransitions (beforeActionOccurrence located) (MoreTransitions (locatedTransition located) NoTransitions)

    0 readNext : {ownersWord, ownersRest : List (L3R61Forward whole)} ->
      (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence located)) ->
      L3R61Partition actor letters ownersWord ownersRest -> L3R62ActorAt nameEq keyEq actor whole next (ownersWord ++ [label stamp]) ->
      (watching : name) -> (selected : List (L3R61Forward whole) ** others : List (L3R61Forward whole) **
        (L3R61Partition watching (letters ++ [label stamp]) selected others,
         L3R62ActorAt nameEq keyEq watching whole next selected))
    readNext {ownersWord} {ownersRest} stamp partitioned advanced watching = case decEq @{nameEq} actor watching of
      Yes Refl => (ownersWord ++ [label stamp] ** ownersRest ** (l3r62SnocOwn partitioned (label stamp) Refl, advanced))
      No distinct => case actorInventory previous watching of
        (selected ** others ** (watches, observed)) =>
          (selected ** others ++ [label stamp] ** (l3r62SnocForeign watches (label stamp) distinct,
            replace {p = \edge => L3R62ActorAt nameEq keyEq watching whole
              (appendTransitions (beforeActionOccurrence located) (MoreTransitions edge NoTransitions)) selected} (sym exact)
              (l3r62ForeignAt nameEq keyEq watching (beforeActionOccurrence located) (LAdvance actor) tag checked (afterActionOccurrence located)
                (trans (cong (\edge => appendTransitions (beforeActionOccurrence located) (MoreTransitions edge (afterActionOccurrence located))) (sym exact))
                  (actionOccurrenceDecomposition located)) (\same => distinct (sym same)) observed)))
