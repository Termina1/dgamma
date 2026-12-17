module DGamma.CP5VestigialPruning

import DGamma.Calculus
import DGamma.Coeffects
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Lemma 57 (1783–1793): a deletion is of a selected resident, retired,
||| Inactive(⊥), with an empty table and no child in the *current* registry.
||| No transition or equivalence on future input words is asserted.
public export
data VestigialPruning :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (names : DecEq name) -> List name ->
  Registry name key value world error -> Registry name key value world error -> Type where
  PruneDone :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {names : DecEq name} -> {withdrawn : List name} ->
    {source : Registry name key value world error} ->
    VestigialPruning {name} {key} {world} {error} {value} names withdrawn source source
  PruneLeaf :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {names : DecEq name} -> {withdrawn : List name} ->
    {source, target : Registry name key value world error} ->
    (actor : name) -> (0 selected : Elem actor withdrawn) ->
    (component : Component key value world error) -> (parent : Parent name) ->
    (table : OwnedTable key value (componentProvisions component)) ->
    (0 found : lookupFiber {name} {key} {world} {error} {value} @{names} actor source = Just (MkFiber component parent True table (Inactive Nothing))) ->
    (0 empty : bindings (ownedValues table) = []) ->
    (0 leaf : hasChild {name} {key} {world} {error} {value} @{names} actor source = False) ->
    VestigialPruning {name} {key} {world} {error} {value} names withdrawn (deleteBinding @{names} actor source) target ->
    VestigialPruning {name} {key} {world} {error} {value} names withdrawn source target

0 consCases : {a : Type} -> {x, y : a} -> {xs : List a} -> Elem x (y :: xs) -> Either (x = y) (Elem x xs)
consCases Here = Left Refl
consCases (There later) = Right later

0 memberExcept : {a : Type} -> {x, y : a} -> {xs : List a} -> Not (x = y) -> Elem x (y :: xs) -> Elem x xs
memberExcept different Here = absurd (different Refl)
memberExcept different (There later) = later

||| Choose one maximum, preserving every differently named occurrence.
record MaximumChoice (a : Type) (rank : a -> Nat) (head : a) (tail : List a) where
  constructor ChooseMaximum
  chosen : a
  others : List a
  0 chosenMember : Elem chosen (head :: tail)
  0 othersMember : (x : a) -> Elem x others -> Elem x (head :: tail)
  0 exceptChosen : (x : a) -> Not (x = chosen) -> Elem x (head :: tail) -> Elem x others
  0 othersLength : length others = length tail
  0 maximumRank : (x : a) -> Elem x (head :: tail) -> LTE (rank x) (rank chosen)

maximumChoice : {a : Type} -> (rank : a -> Nat) -> (head : a) -> (tail : List a) -> MaximumChoice a rank head tail
maximumChoice rank head [] = ChooseMaximum head [] Here (\x, later => There later)
  (\x, diff, here => memberExcept diff here) Refl (\x, here => case here of Here => reflexive)
maximumChoice {a} rank head (next :: tail) = case maximumChoice rank next tail of
  picked => choose picked (isLTE (rank head) (rank (chosen picked)))
  where
    choose : (picked : MaximumChoice a rank next tail) ->
      Dec (LTE (rank head) (rank (chosen picked))) -> MaximumChoice a rank head (next :: tail)
    choose picked (No higher) = ChooseMaximum head (next :: tail) Here (\x, later => There later)
      (\x, diff, present => memberExcept diff present) Refl (\x, present => case present of
        Here => reflexive
        There later => transitive (maximumRank picked x later) (lteSuccLeft (notLTEImpliesGT higher)))
    choose picked (Yes lower) = ChooseMaximum (chosen picked) (head :: others picked)
      (There (chosenMember picked)) (\x, present => case present of
        Here => Here
        There later => There (othersMember picked x later))
      (\x, diff, present => case present of
        Here => Here
        There later => There (exceptChosen picked x diff later))
      (cong S (othersLength picked)) (\x, present => case present of
        Here => lower
        There later => maximumRank picked x later)

0 entryLookup : {a : Type} -> {v : a -> Type} -> (eq : DecEq a) ->
  (actor : a) -> (cell : v actor) -> (entries : List (Binding a v)) ->
  UniqueKeys (bindingKeys entries) -> Elem (Bind actor cell) entries ->
  lookupEntries @{eq} actor entries = Just cell
entryLookup eq actor cell (Bind actor cell :: tail) (UniqueCons fresh unique) Here with (decEq @{eq} actor actor)
  entryLookup eq actor cell (Bind actor cell :: tail) (UniqueCons fresh unique) Here | Yes Refl = Refl
  entryLookup eq actor cell (Bind actor cell :: tail) (UniqueCons fresh unique) Here | No diff = absurd (diff Refl)
entryLookup eq actor cell (Bind other slot :: tail) (UniqueCons fresh unique) (There later) with (decEq @{eq} actor other)
  entryLookup eq actor cell (Bind actor slot :: tail) (UniqueCons fresh unique) (There later) | Yes Refl =
    absurd (fresh (elemMap bindingKey later))
  entryLookup eq actor cell (Bind other slot :: tail) (UniqueCons fresh unique) (There later) | No diff =
    entryLookup eq actor cell tail unique later

0 childFlagParent : {name, key, world, error : Type} -> {value : key -> Type} ->
  (eq : DecEq name) -> (actor, child : name) -> (cell : Fiber name key value world error) ->
  isChildOf {name} {key} {world} {error} {value} @{eq} actor (Bind child cell) = True -> fiberParent cell = ChildOf actor
childFlagParent eq actor child (MkFiber component Root retired table life) Refl impossible
childFlagParent eq actor child (MkFiber component (ChildOf p) retired table life) yes
  with (decEq @{eq} actor p)
  childFlagParent eq actor child (MkFiber component (ChildOf actor) retired table life) yes | Yes Refl = Refl
  childFlagParent eq actor child (MkFiber component (ChildOf p) retired table life) Refl | No diff impossible

0 childEntry : {name, key, world, error : Type} -> {value : key -> Type} ->
  (eq : DecEq name) -> (actor : name) -> (entries : List (Binding name (FiberAt name key value world error))) ->
  hasChildIn {name} {key} {world} {error} {value} @{eq} actor entries = True ->
  (child : name ** cell : Fiber name key value world error **
    (Elem (Bind child cell) entries, fiberParent cell = ChildOf actor))
childEntry eq actor [] Refl impossible
childEntry {name} {key} {world} {error} {value} eq actor (Bind child cell :: tail) yes
  with (isChildOf {name} {key} {world} {error} {value} @{eq} actor (Bind child cell)) proof flag
  childEntry eq actor (Bind child cell :: tail) yes | True =
    (child ** cell ** (Here, childFlagParent eq actor child cell flag))
  childEntry eq actor (Bind child cell :: tail) yes | False = case childEntry eq actor tail yes of
    (other ** slot ** (present, parent)) => (other ** slot ** (There present, parent))

0 noChildWhen : {name, key, world, error : Type} -> {value : key -> Type} ->
  (eq : DecEq name) -> (actor : name) -> (source : Registry name key value world error) ->
  ((child : name) -> (cell : Fiber name key value world error) ->
    lookupFiber {name} {key} {world} {error} {value} @{eq} child source = Just cell ->
    fiberParent cell = ChildOf actor -> Void) -> hasChild {name} {key} {world} {error} {value} @{eq} actor source = False
noChildWhen {name} {key} {world} {error} {value} eq actor (MkCoeffectContext entries unique) reject
  with (hasChildIn {name} {key} {world} {error} {value} @{eq} actor entries) proof observed
  noChildWhen eq actor (MkCoeffectContext entries unique) reject | False = Refl
  noChildWhen eq actor (MkCoeffectContext entries unique) reject | True = case childEntry eq actor entries observed of
    (child ** cell ** (present, parent)) => absurd (reject child cell (entryLookup eq child cell entries unique present) parent)

public export
0 fiberAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> Registry name key value world error -> name -> Maybe (Fiber name key value world error)
fiberAt {name} {key} {world} {error} {value} eq source actor = lookupFiber @{eq} actor source

public export
data DormantForPruning : {name, key, world, error : Type} -> {value : key -> Type} ->
  Fiber name key value world error -> Type where
  Dormant : {name, key, world, error : Type} -> {value : key -> Type} ->
    (component : Component key value world error) -> (parent : Parent name) ->
    (table : OwnedTable key value (componentProvisions component)) ->
    (0 empty : bindings (ownedValues table) = []) ->
    DormantForPruning (the (Fiber name key value world error) (MkFiber component parent True table (Inactive Nothing)))

||| At each step, the unfinished withdrawal set contains every surviving
||| child of a selected resident, and the original ranks increase on edges.
public export
record PruningRoster
  (name, key, world, error : Type) (value : key -> Type) (eq : DecEq name)
  (rank : name -> Nat) (pending : List name) (source : Registry name key value world error) where
  constructor MkPruningRoster
  0 pendingDormant : (actor : name) -> Elem actor pending -> (cell : Fiber name key value world error) ->
    fiberAt {name} {key} {world} {error} {value} eq source actor = Just cell -> DormantForPruning cell
  0 pendingChild : (actor : name) -> Elem actor pending -> (child : name) -> (cell : Fiber name key value world error) ->
    fiberAt {name} {key} {world} {error} {value} eq source child = Just cell -> fiberParent cell = ChildOf actor -> Elem child pending
  0 rankedChild : (actor, child : name) -> (parent, cell : Fiber name key value world error) ->
    fiberAt {name} {key} {world} {error} {value} eq source actor = Just parent -> fiberAt {name} {key} {world} {error} {value} eq source child = Just cell ->
    fiberParent cell = ChildOf actor -> LT (rank actor) (rank child)

||| Every pending name has disappeared, with the steps individually licensed
||| only for names on the supplied reduction withdrawal list.
public export
record PrunedRegistry
  (name, key, world, error : Type) (value : key -> Type) (eq : DecEq name)
  (withdrawn, pending : List name) (source : Registry name key value world error) where
  constructor MkPrunedRegistry
  prunedRegistry : Registry name key value world error
  0 pruningSteps : VestigialPruning {name} {key} {world} {error} {value} eq withdrawn source prunedRegistry
  0 prunedMissing : (actor : name) -> Elem actor pending -> fiberAt {name} {key} {world} {error} {value} eq prunedRegistry actor = Nothing

0 shrinkRoster : {name, key, world, error : Type} -> {value : key -> Type} ->
  {eq : DecEq name} -> {rank : name -> Nat} ->
  {head : name} -> {tail : List name} ->
  {source, middle : Registry name key value world error} ->
  (picked : MaximumChoice name rank head tail) ->
  PruningRoster name key world error value eq rank (head :: tail) source ->
  fiberAt {name} {key} {world} {error} {value} eq middle (chosen picked) = Nothing ->
  ((actor : name) -> (cell : Fiber name key value world error) ->
    fiberAt {name} {key} {world} {error} {value} eq middle actor = Just cell ->
    fiberAt {name} {key} {world} {error} {value} eq source actor = Just cell) ->
  PruningRoster name key world error value eq rank (others picked) middle
shrinkRoster {name} {key} {world} {error} {value} {eq} {middle} picked roster absent inherited = MkPruningRoster
  (\actor, member, cell, atCell => pendingDormant roster actor (othersMember picked actor member) cell (inherited actor cell atCell))
  (\actor, member, child, cell, found, owns => exceptChosen picked child (survives child cell found)
    (pendingChild roster actor (othersMember picked actor member) child cell (inherited child cell found) owns))
  (\actor, child, parent, cell, atParent, atChild, owns =>
    rankedChild roster actor child parent cell (inherited actor parent atParent) (inherited child cell atChild) owns)
  where
    0 survives : (child : name) -> (cell : Fiber name key value world error) ->
      fiberAt {name} {key} {world} {error} {value} eq middle child = Just cell -> Not (child = chosen picked)
    survives child cell found same = absurd (trans (sym found) (trans
      (cong (fiberAt {name} {key} {world} {error} {value} eq middle) same) absent))

0 leafAtMaximum : {name, key, world, error : Type} -> {value : key -> Type} ->
  {eq : DecEq name} -> {rank : name -> Nat} -> {head : name} -> {tail : List name} ->
  {source : Registry name key value world error} ->
  (picked : MaximumChoice name rank head tail) ->
  PruningRoster name key world error value eq rank (head :: tail) source ->
  (cell : Fiber name key value world error) ->
  fiberAt {name} {key} {world} {error} {value} eq source (chosen picked) = Just cell ->
  hasChild {name} {key} {world} {error} {value} @{eq} (chosen picked) source = False
leafAtMaximum {name} {key} {world} {error} {value} {eq} {rank} {source} picked roster cell found =
  noChildWhen {name} {key} {world} {error} {value} eq (chosen picked) source (\child, row, atChild, parent =>
    succNotLTEpred (transitive (rankedChild roster (chosen picked) child cell row found atChild parent)
      (maximumRank picked child (pendingChild roster (chosen picked) (chosenMember picked) child row atChild parent))))

0 freshLookup : {a : Type} -> {v : a -> Type} -> (eq : DecEq a) -> (actor : a) ->
  (entries : List (Binding a v)) -> Not (Elem actor (bindingKeys entries)) -> lookupEntries @{eq} actor entries = Nothing
freshLookup eq actor [] fresh = Refl
freshLookup eq actor (Bind current cell :: rest) fresh with (decEq @{eq} actor current)
  freshLookup eq actor (Bind actor cell :: rest) fresh | Yes Refl = absurd (fresh Here)
  freshLookup eq actor (Bind current cell :: rest) fresh | No different = freshLookup eq actor rest (fresh . There)

0 prunerDeleteSelf : {a : Type} -> {v : a -> Type} -> (eq : DecEq a) -> (actor : a) ->
  (source : CoeffectContext a v) -> lookupBinding @{eq} actor (deleteBinding @{eq} actor source) = Nothing
prunerDeleteSelf eq actor (MkCoeffectContext entries unique) =
  freshLookup eq actor (deleteEntries @{eq} actor entries) (deletedKeyNotElem @{eq} actor entries unique)

0 leafLookupBack : {name, key, world, error : Type} -> {value : key -> Type} ->
  (eq : DecEq name) -> (source : Registry name key value world error) -> (removed, actor : name) ->
  (cell : Fiber name key value world error) ->
  fiberAt {name} {key} {world} {error} {value} eq (deleteBinding @{eq} removed source) actor = Just cell ->
  fiberAt {name} {key} {world} {error} {value} eq source actor = Just cell
leafLookupBack eq source removed actor cell found = case decEq @{eq} actor removed of
  Yes Refl => absurd (trans (sym found) (prunerDeleteSelf eq removed source))
  No different => trans (sym (lookupDeleteOther @{eq} actor removed different source)) found

export
0 pruningLookupOutside : {name, key, world, error : Type} -> {value : key -> Type} ->
  {eq : DecEq name} -> {withdrawn : List name} -> {source, target : Registry name key value world error} ->
  VestigialPruning {name} {key} {world} {error} {value} eq withdrawn source target ->
  (actor : name) -> Not (Elem actor withdrawn) ->
  fiberAt {name} {key} {world} {error} {value} eq target actor = fiberAt {name} {key} {world} {error} {value} eq source actor
pruningLookupOutside PruneDone actor outside = Refl
pruningLookupOutside {eq} {source} (PruneLeaf removed selected _ _ _ _ _ _ rest) actor outside =
  trans (pruningLookupOutside rest actor outside)
    (lookupDeleteOther @{eq} actor removed (\Refl => outside selected) source)

0 pruningLookupBack : {name, key, world, error : Type} -> {value : key -> Type} ->
  {eq : DecEq name} -> {withdrawn : List name} -> {source, target : Registry name key value world error} ->
  VestigialPruning {name} {key} {world} {error} {value} eq withdrawn source target ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  fiberAt {name} {key} {world} {error} {value} eq target actor = Just cell ->
  fiberAt {name} {key} {world} {error} {value} eq source actor = Just cell
pruningLookupBack PruneDone actor cell found = found
pruningLookupBack {eq} {source} (PruneLeaf removed _ _ _ _ _ _ _ rest) actor cell found =
  leafLookupBack eq source removed actor cell (pruningLookupBack rest actor cell found)

0 pruningKeepsAbsence : {name, key, world, error : Type} -> {value : key -> Type} ->
  {eq : DecEq name} -> {withdrawn : List name} -> {source, target : Registry name key value world error} ->
  VestigialPruning {name} {key} {world} {error} {value} eq withdrawn source target ->
  (actor : name) -> fiberAt {name} {key} {world} {error} {value} eq source actor = Nothing ->
  fiberAt {name} {key} {world} {error} {value} eq target actor = Nothing
pruningKeepsAbsence {name} {key} {world} {error} {value} {eq} {target} steps actor absent =
  check (fiberAt {name} {key} {world} {error} {value} eq target actor) Refl
  where
    0 check : (seen : Maybe (Fiber name key value world error)) ->
      fiberAt {name} {key} {world} {error} {value} eq target actor = seen -> seen = Nothing
    check Nothing found = Refl
    check (Just cell) found = absurd (trans (sym (pruningLookupBack steps actor cell found)) absent)

0 chosenAndRestMissing : {name, key, world, error : Type} -> {value : key -> Type} ->
  {eq : DecEq name} -> {rank : name -> Nat} -> {head : name} -> {tail, withdrawn : List name} ->
  {middle : Registry name key value world error} -> (picked : MaximumChoice name rank head tail) ->
  fiberAt {name} {key} {world} {error} {value} eq middle (chosen picked) = Nothing ->
  (done : PrunedRegistry name key world error value eq withdrawn (others picked) middle) ->
  (actor : name) -> Elem actor (head :: tail) -> fiberAt {name} {key} {world} {error} {value} eq (prunedRegistry done) actor = Nothing
chosenAndRestMissing {eq} picked gone done actor member = case decEq @{eq} actor (chosen picked) of
  Yes Refl => pruningKeepsAbsence (pruningSteps done) actor gone
  No different => prunedMissing done actor (exceptChosen picked actor different member)

0 pruneWithFuel : {name, key, world, error : Type} -> {value : key -> Type} ->
  {eq : DecEq name} -> {rank : name -> Nat} -> {withdrawn : List name} ->
  (fuel : Nat) -> (pending : List name) -> length pending = fuel ->
  (source : Registry name key value world error) ->
  ((actor : name) -> Elem actor pending -> Elem actor withdrawn) ->
  PruningRoster name key world error value eq rank pending source ->
  PrunedRegistry name key world error value eq withdrawn pending source
pruneWithFuel Z [] _ source selected roster = MkPrunedRegistry source PruneDone (\_, member => absurd member)
pruneWithFuel Z (_ :: _) Refl source selected roster impossible
pruneWithFuel (S k) [] Refl source selected roster impossible
pruneWithFuel {name} {key} {world} {error} {value} {eq} {rank} {withdrawn} (S k) (head :: tail) lengthExact source selected roster =
  inspect (maximumChoice rank head tail)
  where
    0 finish : (picked : MaximumChoice name rank head tail) ->
      (middle : Registry name key value world error) ->
      (gone : fiberAt {name} {key} {world} {error} {value} eq middle (chosen picked) = Nothing) ->
      ((actor : name) -> (cell : Fiber name key value world error) ->
        fiberAt {name} {key} {world} {error} {value} eq middle actor = Just cell ->
        fiberAt {name} {key} {world} {error} {value} eq source actor = Just cell) ->
      ((target : Registry name key value world error) ->
        VestigialPruning {name} {key} {world} {error} {value} eq withdrawn middle target ->
        VestigialPruning {name} {key} {world} {error} {value} eq withdrawn source target) ->
      PrunedRegistry name key world error value eq withdrawn (head :: tail) source
    finish picked middle gone inherit prepend = case pruneWithFuel k (others picked)
        (trans (othersLength picked) (injective lengthExact)) middle
        (\actor, member => selected actor (othersMember picked actor member))
        (shrinkRoster picked roster gone inherit) of
      done => MkPrunedRegistry (prunedRegistry done) (prepend (prunedRegistry done) (pruningSteps done))
        (chosenAndRestMissing picked gone done)

    0 deleteLeaf : (picked : MaximumChoice name rank head tail) -> (cell : Fiber name key value world error) ->
      fiberAt {name} {key} {world} {error} {value} eq source (chosen picked) = Just cell ->
      DormantForPruning cell -> PrunedRegistry name key world error value eq withdrawn (head :: tail) source
    deleteLeaf picked _ found (Dormant component parent table empty) = finish picked
      (deleteBinding @{eq} (chosen picked) source) (prunerDeleteSelf eq (chosen picked) source)
      (leafLookupBack eq source (chosen picked)) (\target, rest => PruneLeaf (chosen picked)
        (selected (chosen picked) (chosenMember picked)) component parent table found empty
        (leafAtMaximum picked roster _ found) rest)

    0 see : (picked : MaximumChoice name rank head tail) -> (seen : Maybe (Fiber name key value world error)) ->
      fiberAt {name} {key} {world} {error} {value} eq source (chosen picked) = seen ->
      PrunedRegistry name key world error value eq withdrawn (head :: tail) source
    see picked Nothing absent = finish picked source absent (\_, _, found => found) (\_, steps => steps)
    see picked (Just cell) found = deleteLeaf picked cell found
      (pendingDormant roster (chosen picked) (chosenMember picked) cell found)

    0 inspect : MaximumChoice name rank head tail ->
      PrunedRegistry name key world error value eq withdrawn (head :: tail) source
    inspect picked = see picked (fiberAt {name} {key} {world} {error} {value} eq source (chosen picked)) Refl

||| Parent-before-child ranks give a legal child-first execution of exactly
||| the indicated omissions. A name already absent requires no deletion.
export
0 pruneVestigial : {name, key, world, error : Type} -> {value : key -> Type} ->
  {eq : DecEq name} -> (rank : name -> Nat) -> (withdrawn : List name) ->
  (source : Registry name key value world error) ->
  PruningRoster name key world error value eq rank withdrawn source ->
  PrunedRegistry name key world error value eq withdrawn withdrawn source
pruneVestigial rank withdrawn source roster =
  pruneWithFuel (length withdrawn) withdrawn Refl source (\_, member => member) roster

||| The physical deletion word, excluding requested names already absent.
public export
0 pruningActors : {name, key, world, error : Type} -> {value : key -> Type} ->
  {eq : DecEq name} -> {withdrawn : List name} -> {source, target : Registry name key value world error} ->
  VestigialPruning {name} {key} {world} {error} {value} eq withdrawn source target -> List name
pruningActors PruneDone = []
pruningActors (PruneLeaf actor _ _ _ _ _ _ _ rest) = actor :: pruningActors rest

export
0 pruningActorOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {eq : DecEq name} -> {withdrawn : List name} -> {source, target : Registry name key value world error} ->
  (plan : VestigialPruning {name} {key} {world} {error} {value} eq withdrawn source target) ->
  (actor : name) -> Elem actor (pruningActors plan) ->
  (cell : Fiber name key value world error **
    (Elem actor withdrawn, fiberAt {name} {key} {world} {error} {value} eq source actor = Just cell))
pruningActorOrigin PruneDone actor member = absurd member
pruningActorOrigin (PruneLeaf actor selected component parent table found _ _ rest) actor Here =
  (MkFiber component parent True table (Inactive Nothing) ** (selected, found))
pruningActorOrigin {eq} {source} (PruneLeaf removed _ _ _ _ _ _ _ rest) actor (There later) =
  case pruningActorOrigin rest actor later of
    (cell ** (selected, found)) => (cell ** (selected, leafLookupBack eq source removed actor cell found))

0 noPruneAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {eq : DecEq name} -> {withdrawn : List name} -> {source, target : Registry name key value world error} ->
  (plan : VestigialPruning {name} {key} {world} {error} {value} eq withdrawn source target) ->
  (actor : name) -> Not (Elem actor (pruningActors plan)) ->
  fiberAt {name} {key} {world} {error} {value} eq target actor = fiberAt {name} {key} {world} {error} {value} eq source actor
noPruneAt PruneDone actor outside = Refl
noPruneAt {eq} {source} (PruneLeaf removed _ _ _ _ _ _ _ rest) actor outside =
  trans (noPruneAt rest actor (outside . There))
    (lookupDeleteOther @{eq} actor removed (\Refl => outside Here) source)

||| A listed name that actually existed is physically deleted, not just
||| made unobservable; an already absent name yields no physical deletion.
export
0 pruningDeletesAllPresent : {name, key, world, error : Type} -> {value : key -> Type} ->
  {eq : DecEq name} -> {withdrawn, pending : List name} -> {source : Registry name key value world error} ->
  (done : PrunedRegistry name key world error value eq withdrawn pending source) ->
  (actor : name) -> Elem actor pending -> (cell : Fiber name key value world error) ->
  fiberAt {name} {key} {world} {error} {value} eq source actor = Just cell -> Elem actor (pruningActors (pruningSteps done))
pruningDeletesAllPresent {eq} done actor selected cell found = case isElem @{eq} actor (pruningActors (pruningSteps done)) of
  Yes deleted => deleted
  No kept => absurd (trans (sym (prunedMissing done actor selected)) (trans (noPruneAt (pruningSteps done) actor kept) found))

export
0 pruningActorsUnique : {name, key, world, error : Type} -> {value : key -> Type} ->
  {eq : DecEq name} -> {withdrawn : List name} -> {source, target : Registry name key value world error} ->
  (plan : VestigialPruning {name} {key} {world} {error} {value} eq withdrawn source target) -> UniqueKeys (pruningActors plan)
pruningActorsUnique PruneDone = UniqueNil
pruningActorsUnique {eq} {source} (PruneLeaf actor _ _ _ _ _ _ _ rest) = UniqueCons
  (\duplicate => case pruningActorOrigin rest actor duplicate of
     (_ ** (_, found)) => absurd (trans (sym found) (prunerDeleteSelf eq actor source)))
  (pruningActorsUnique rest)
