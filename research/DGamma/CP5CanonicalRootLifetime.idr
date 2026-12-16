module DGamma.CP5CanonicalRootLifetime

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionBoundaryRetained
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5CanonicalCheckedWord
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

private
0 deleteAfterFreshReplace : {key : Type} -> {value : key -> Type} ->
  (eq : DecEq key) -> (actor : key) -> (old, next : value actor) -> (table : CoeffectContext key value) ->
  (0 absent : lookupBinding @{eq} actor table = Nothing) ->
  deleteBinding @{eq} actor (replaceBinding @{eq} actor next (insertBinding @{eq} actor old table absent)) = table
deleteAfterFreshReplace eq actor old next (MkCoeffectContext entries unique) absent with (decEq @{eq} actor actor) proof compared
  deleteAfterFreshReplace eq actor old next (MkCoeffectContext entries unique) absent | Yes Refl = rewrite compared in Refl
  deleteAfterFreshReplace eq actor old next (MkCoeffectContext entries unique) absent | No reject = void (reject Refl)

private
0 rootInsertView : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (component : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) -> (tag : RuleTag) ->
  (inserted : SystemState name key value world error) ->
  applyAction @{ne} @{ke} (OInsert actor Root component) (MkSystemState ambient source) = Just (tag, inserted) ->
  InsertSuccessView name key world error value ne actor Root component ambient source tag inserted
rootInsertView ne ke actor component ambient source tag inserted ran
  with (provisionsDisjointFrom @{ke} (componentProvisions component) (registryFibers source))
  rootInsertView ne ke actor component ambient source tag inserted ran | False = void (nothingIsNotJust ran)
  rootInsertView ne ke actor component ambient source tag inserted ran | True
    with (setFresh @{ne} actor (freshFiber component Root) source) proof freshened
    rootInsertView ne ke actor component ambient source tag inserted ran | True | Nothing = void (nothingIsNotJust ran)
    rootInsertView ne ke actor component ambient source tag inserted ran | True | Just update = case justInjective ran of
      Refl => rewrite setFreshAfter ne actor (freshFiber component Root) source update freshened in
        MkInsertSuccessView (setFreshAbsent ne actor (freshFiber component Root) source update freshened)

||| A complete root reservation, with no lifecycle steps in that lifetime,
||| is an exact state loop. This is stronger than an endpoint quotient: the
||| registry is restored in the same list order with the original uniqueness
||| witness. The insertion/retirement/removal guards are all actually checked.
export
0 rootLifetimeReturns : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (component : Component key value world error) ->
  (start, inserted, retired, released : SystemState name key value world error) -> (birthTag, retireTag, removeTag : RuleTag) ->
  checkedApplyAction @{ne} @{ke} (OInsert actor Root component) start = Just (birthTag, inserted) ->
  checkedApplyAction @{ne} @{ke} (ORetire actor) inserted = Just (retireTag, retired) ->
  checkedApplyAction @{ne} @{ke} (ORemove actor) retired = Just (removeTag, released) -> released = start
rootLifetimeReturns ne ke actor component start@(MkSystemState ambient registry) inserted retired released birthTag retireTag removeTag birth mark remove =
  case rootInsertView ne ke actor component ambient registry birthTag inserted
    (checkedActionProjects ne ke (OInsert actor Root component) start inserted birthTag birth) of
    MkInsertSuccessView absent =>
      case retireSuccessView ne ke actor ambient (insertBinding @{ne} actor (freshFiber component Root) registry absent) retireTag retired
        (checkedActionProjects ne ke (ORetire actor)
          (MkSystemState ambient (insertBinding @{ne} actor (freshFiber component Root) registry absent)) retired retireTag mark) of
        MkRetireSuccessView old _ =>
          case removeSuccessView ne ke actor ambient
            (replaceBinding @{ne} actor (retireFiber old) (insertBinding @{ne} actor (freshFiber component Root) registry absent))
            removeTag released (checkedActionProjects ne ke (ORemove actor) (MkSystemState ambient
              (replaceBinding @{ne} actor (retireFiber old) (insertBinding @{ne} actor (freshFiber component Root) registry absent)))
              released removeTag remove) of
            MkRemoveSuccessView _ _ _ _ => cong (MkSystemState ambient)
              (deleteAfterFreshReplace ne actor (freshFiber component Root) (retireFiber old) registry absent)

||| A macro is still a native three-edge trace, with actual guards and a
||| certified return to the exact cut. Adjacent steps are not being assumed
||| to commute across an occupied declaration interval.
public export
record RootLifetime (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (actor : name) (component : Component key value world error)
  (base : SystemState name key value world error) where
  constructor MkRootLifetime
  justBorn : SystemState name key value world error
  justRetired : SystemState name key value world error
  bornTag : RuleTag
  retiredTag : RuleTag
  removedTag : RuleTag
  0 bornChecked : checkedApplyAction @{ne} @{ke} (OInsert actor Root component) base = Just (bornTag, justBorn)
  0 retiredChecked : checkedApplyAction @{ne} @{ke} (ORetire actor) justBorn = Just (retiredTag, justRetired)
  0 removedChecked : checkedApplyAction @{ne} @{ke} (ORemove actor) justRetired = Just (removedTag, base)

public export
0 rootLifetimeTape : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {base : SystemState name key value world error} ->
  RootLifetime name key world error value ne ke actor component base -> Transitions base base
rootLifetimeTape {ne} {ke} {actor} {component} (MkRootLifetime born retired birthTag retireTag removeTag birth mark remove) =
  MoreTransitions (Fired ne ke (OInsert actor Root component) birthTag birth)
    (MoreTransitions (Fired ne ke (ORetire actor) retireTag mark)
      (MoreTransitions (Fired ne ke (ORemove actor) removeTag remove) NoTransitions))

||| Refusal identifies the exact blocked guard at the earlier cut, after at
||| most the two checked preparatory edges. The three failure modes are not
||| claims about unrelated later cuts or failures of a path chosen elsewhere.
public export
data RootLifetimeRefused : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (component : Component key value world error) ->
  SystemState name key value world error -> Type where
  RootBirthRefused : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
    {base : SystemState name key value world error} ->
    (0 absent : checkedApplyAction @{ne} @{ke} (OInsert actor Root component) base = Nothing) ->
    RootLifetimeRefused ne ke actor component base
  RootRetireRefused : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
    {base, born : SystemState name key value world error} -> {tag : RuleTag} ->
    (0 inserted : checkedApplyAction @{ne} @{ke} (OInsert actor Root component) base = Just (tag, born)) ->
    (0 absent : checkedApplyAction @{ne} @{ke} (ORetire actor) born = Nothing) ->
    RootLifetimeRefused ne ke actor component base
  RootRemoveRefused : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
    {base, born, retired : SystemState name key value world error} -> {tagB, tagR : RuleTag} ->
    (0 inserted : checkedApplyAction @{ne} @{ke} (OInsert actor Root component) base = Just (tagB, born)) ->
    (0 marked : checkedApplyAction @{ne} @{ke} (ORetire actor) born = Just (tagR, retired)) ->
    (0 absent : checkedApplyAction @{ne} @{ke} (ORemove actor) retired = Nothing) ->
    RootLifetimeRefused ne ke actor component base

export
0 checkRootLifetime : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (component : Component key value world error) ->
  (base : SystemState name key value world error) ->
  Either (RootLifetimeRefused ne ke actor component base) (RootLifetime name key world error value ne ke actor component base)
checkRootLifetime ne ke actor component base = observeBirth (checkedApplyAction @{ne} @{ke} (OInsert actor Root component) base) Refl
  where
    0 supports : {born, retired : SystemState name key value world error} -> {tagB, tagR : RuleTag} ->
      checkedApplyAction @{ne} @{ke} (OInsert actor Root component) base = Just (tagB, born) ->
      checkedApplyAction @{ne} @{ke} (ORetire actor) born = Just (tagR, retired) ->
      (result : Maybe (RuleTag, SystemState name key value world error)) -> checkedApplyAction @{ne} @{ke} (ORemove actor) retired = result ->
      Either (RootLifetimeRefused ne ke actor component base) (RootLifetime name key world error value ne ke actor component base)
    supports birth mark Nothing blocked = Left (RootRemoveRefused birth mark blocked)
    supports {born} {retired} {tagB} {tagR} birth mark (Just (tagU, released)) removed =
      Right (MkRootLifetime born retired tagB tagR tagU birth mark
        (trans removed (cong (\state => Just (tagU, state))
          (rootLifetimeReturns ne ke actor component base born retired released tagB tagR tagU birth mark removed))))

    0 observeRetire : {born : SystemState name key value world error} -> {tagB : RuleTag} ->
      checkedApplyAction @{ne} @{ke} (OInsert actor Root component) base = Just (tagB, born) ->
      (result : Maybe (RuleTag, SystemState name key value world error)) -> checkedApplyAction @{ne} @{ke} (ORetire actor) born = result ->
      Either (RootLifetimeRefused ne ke actor component base) (RootLifetime name key world error value ne ke actor component base)
    observeRetire birth Nothing blocked = Left (RootRetireRefused birth blocked)
    observeRetire birth (Just (tagR, retired)) mark = supports birth mark (checkedApplyAction @{ne} @{ke} (ORemove actor) retired) Refl

    0 observeBirth : (result : Maybe (RuleTag, SystemState name key value world error)) ->
      checkedApplyAction @{ne} @{ke} (OInsert actor Root component) base = result ->
      Either (RootLifetimeRefused ne ke actor component base) (RootLifetime name key world error value ne ke actor component base)
    observeBirth Nothing blocked = Left (RootBirthRefused blocked)
    observeBirth (Just (tagB, born)) birth = observeRetire birth (checkedApplyAction @{ne} @{ke} (ORetire actor) born) Refl

||| Every skipped earlier cut carries a concrete native refusal certificate.
||| The chosen macro is always checked at its own actual insertion cut.
public export
data RootLifetimePlacement : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (component : Component key value world error) ->
  {first, end : SystemState name key value world error} -> Transitions first end -> Type where
  RootLifetimeHere : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
    {first, end : SystemState name key value world error} ->
    (rest : Transitions first end) -> RootLifetime name key world error value ne ke actor component first ->
    RootLifetimePlacement ne ke actor component rest
  RootLifetimeLater : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
    {first, cut, end : SystemState name key value world error} ->
    (step : Transition first cut) -> (rest : Transitions cut end) ->
    RootLifetimeRefused ne ke actor component first -> RootLifetimePlacement ne ke actor component rest ->
    RootLifetimePlacement ne ke actor component (MoreTransitions step rest)

||| Move one complete, contiguous root lifetime as a unit. The given checked
||| original tail lifetime provides a valid fallback; earlier locations are
||| all tested in chronological order, not justified by unconditional hoisting.
export
0 placeRootLifetime : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (component : Component key value world error) ->
  {first, end : SystemState name key value world error} ->
  (travel : Transitions first end) -> RootLifetime name key world error value ne ke actor component end ->
  RootLifetimePlacement ne ke actor component travel
placeRootLifetime ne ke actor component NoTransitions original = RootLifetimeHere NoTransitions original
placeRootLifetime ne ke actor component (MoreTransitions {first} step rest) original =
  case checkRootLifetime ne ke actor component first of
    Right accepted => RootLifetimeHere (MoreTransitions step rest) accepted
    Left refused => RootLifetimeLater step rest refused (placeRootLifetime ne ke actor component rest original)

||| Native realization by inserting a state loop at the selected cut. No
||| replay of the surrounding dependent tape or equality of function-valued
||| effect maps is needed, since `rootLifetimeTape` returns to the exact cut.
public export
0 realizeRootLifetimePlacement : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {first, end : SystemState name key value world error} -> {travel : Transitions first end} ->
  RootLifetimePlacement ne ke actor component travel -> Transitions first end
realizeRootLifetimePlacement (RootLifetimeHere rest accepted) = appendTransitions (rootLifetimeTape accepted) rest
realizeRootLifetimePlacement (RootLifetimeLater step rest refused later) = MoreTransitions step (realizeRootLifetimePlacement later)

private
0 rootLookupAfterReplace : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> (old, next : Fiber name key value world error) ->
  (source : Registry name key value world error) -> lookupFiber @{ne} actor source = Just old ->
  lookupFiber @{ne} actor (replaceBinding @{ne} actor next source) = Just next
rootLookupAfterReplace ne actor old next (MkCoeffectContext entries _) found = lookupReplaceEntries @{ne} actor old next entries found

private
0 readMacroControls : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (component : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  (0 absent : lookupFiber {key} {value} {world} {error} @{ne} actor source = Nothing) ->
  (retired : SystemState name key value world error) -> (tagR : RuleTag) ->
  checkedApplyAction @{ne} @{ke} (ORetire actor)
    (MkSystemState ambient (insertBinding @{ne} actor (freshFiber component Root) source absent)) = Just (tagR, retired) ->
  (rootCommand {name} {key} {world} {error} {value} ne (MkSystemState ambient (insertBinding @{ne} actor (freshFiber component Root) source absent)) (ORetire actor) = True,
    rootCommand ne retired (ORemove actor) = True)
readMacroControls ne ke actor component ambient source absent retired tagR marked =
  case retireSuccessView ne ke actor ambient (insertBinding @{ne} actor (freshFiber component Root) source absent) tagR retired
    (checkedActionProjects ne ke (ORetire actor) (MkSystemState ambient (insertBinding @{ne} actor (freshFiber component Root) source absent))
      retired tagR marked) of
    MkRetireSuccessView old found => case justInjective (trans (sym found) (lookupInserted @{ne} actor (freshFiber component Root) source absent)) of
      Refl => (rewrite lookupInserted @{ne} actor (freshFiber component Root) source absent in Refl,
        rewrite rootLookupAfterReplace ne actor (freshFiber component Root) (retireFiber (freshFiber component Root))
          (insertBinding @{ne} actor (freshFiber component Root) source absent) found in Refl)

export
0 rootLifetimeProjection : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {base : SystemState name key value world error} -> (loop : RootLifetime name key world error value ne ke actor component base) ->
  rootProjection ne (rootLifetimeTape loop) = [OInsert actor Root component, ORetire actor, ORemove actor]
rootLifetimeProjection {ne} {ke} {actor} {component} {base = start@(MkSystemState ambient source)}
  (MkRootLifetime born retired tagB tagR tagU inserted marked removed) =
    case rootInsertView ne ke actor component ambient source tagB born
      (checkedActionProjects ne ke (OInsert actor Root component) start born tagB inserted) of
      MkInsertSuccessView absent => case readMacroControls ne ke actor component ambient source absent retired tagR marked of
        (readRetire, readRemove) => rewrite readRetire in rewrite readRemove in Refl

||| Only shifts across segments without a root command preserve the given
||| root projection. No such restriction is imposed on the generated-control
||| interleaving, whose own physical sequence is unchanged by the inserted
||| root-only macro.
export
0 placedRootProjection : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {first, end : SystemState name key value world error} -> {travel : Transitions first end} ->
  (placed : RootLifetimePlacement ne ke actor component travel) -> NoRootOrchestration ne travel ->
  rootProjection ne (realizeRootLifetimePlacement placed) = [OInsert actor Root component, ORetire actor, ORemove actor]
placedRootProjection {ne} {actor} {component} (RootLifetimeHere rest accepted) noRoots =
  trans (rootProjectionAppend ne (rootLifetimeTape accepted) rest)
    (trans (cong (++ rootProjection ne rest) (rootLifetimeProjection accepted))
      (cong ([OInsert actor Root component, ORetire actor, ORemove actor] ++) (noRootProjection ne rest noRoots)))
placedRootProjection {ne} {first} (RootLifetimeLater step rest refused later) (NoRootOrchestrationStep step rest reject tail) =
  observe (rootCommand ne first (transitionAction step)) Refl
  where
    0 observe : (flag : Bool) -> rootCommand ne first (transitionAction step) = flag ->
      rootProjection ne (MoreTransitions step (realizeRootLifetimePlacement later)) = [OInsert actor Root component, ORetire actor, ORemove actor]
    observe False checked = rewrite checked in placedRootProjection later tail
    observe True checked = void (reject (rootStepFromFlag ne step checked))

export
0 rootLifetimeOfWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  CanonicalWord ne ke [OInsert actor Root component, ORetire actor, ORemove actor] trace ->
  (end = first, RootLifetime name key world error value ne ke actor component first)
rootLifetimeOfWord {ne} {ke} {actor} {component} {first} {end} word = case word of
  WordStep {middle = born} _ tagB inserted _ afterBirth => case afterBirth of
    WordStep {middle = retired} _ tagR marked _ afterRetire => case afterRetire of
      WordStep _ tagU removed _ empty => case empty of
        WordEnd => hold born retired tagB tagR tagU inserted marked removed
  where
    0 hold : (born, retired : SystemState name key value world error) -> (tagB, tagR, tagU : RuleTag) ->
      checkedApplyAction @{ne} @{ke} (OInsert actor Root component) first = Just (tagB, born) ->
      checkedApplyAction @{ne} @{ke} (ORetire actor) born = Just (tagR, retired) ->
      checkedApplyAction @{ne} @{ke} (ORemove actor) retired = Just (tagU, end) ->
      (end = first, RootLifetime name key world error value ne ke actor component first)
    hold born retired tagB tagR tagU inserted marked removed =
      let 0 home = rootLifetimeReturns ne ke actor component first born retired end tagB tagR tagU inserted marked removed in
      (home, MkRootLifetime born retired tagB tagR tagU inserted marked (trans removed (cong (\s => Just (tagU, s)) home)))

export
0 noDisagreeingMacroRefusal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {base : SystemState name key value world error} ->
  RootLifetime name key world error value ne ke actor component base -> Not (RootLifetimeRefused ne ke actor component base)
noDisagreeingMacroRefusal accept (RootBirthRefused blocked) = nothingIsNotJust (trans (sym blocked) (bornChecked accept))
noDisagreeingMacroRefusal accept (RootRetireRefused inserted blocked) = case justInjective (trans (sym inserted) (bornChecked accept)) of
  Refl => nothingIsNotJust (trans (sym blocked) (retiredChecked accept))
noDisagreeingMacroRefusal accept (RootRemoveRefused inserted marked blocked) = case justInjective (trans (sym inserted) (bornChecked accept)) of
  Refl => case justInjective (trans (sym marked) (retiredChecked accept)) of
    Refl => nothingIsNotJust (trans (sym blocked) (removedChecked accept))

export
0 realizeLegalFront : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (component : Component key value world error) ->
  {first, end : SystemState name key value world error} -> (travel : Transitions first end) ->
  (original : RootLifetime name key world error value ne ke actor component end) ->
  RootLifetime name key world error value ne ke actor component first ->
  (front : RootLifetime name key world error value ne ke actor component first **
    realizeRootLifetimePlacement (placeRootLifetime ne ke actor component travel original) = appendTransitions (rootLifetimeTape front) travel)
realizeLegalFront ne ke actor component NoTransitions original valid = (original ** Refl)
realizeLegalFront ne ke actor component (MoreTransitions {first} step rest) original valid with (checkRootLifetime ne ke actor component first)
  realizeLegalFront ne ke actor component (MoreTransitions step rest) original valid | Right fresh = (fresh ** Refl)
  realizeLegalFront ne ke actor component (MoreTransitions step rest) original valid | Left refused = void (noDisagreeingMacroRefusal valid refused)

export
0 rootLifetimeActions : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {base : SystemState name key value world error} -> (loop : RootLifetime name key world error value ne ke actor component base) ->
  allNativeActions (rootLifetimeTape loop) = [OInsert actor Root component, ORetire actor, ORemove actor]
rootLifetimeActions (MkRootLifetime _ _ _ _ _ _ _ _) = Refl

export
0 rootLifetimeWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {base : SystemState name key value world error} -> (loop : RootLifetime name key world error value ne ke actor component base) ->
  CanonicalWord ne ke [OInsert actor Root component, ORetire actor, ORemove actor] (rootLifetimeTape loop)
rootLifetimeWord {ne} {ke} {actor} {component} (MkRootLifetime born retired tagB tagR tagU inserted marked removed) =
  WordStep (OInsert actor Root component) tagB inserted
    (MoreTransitions (Fired ne ke (ORetire actor) tagR marked)
      (MoreTransitions (Fired ne ke (ORemove actor) tagU removed) NoTransitions))
    (WordStep (ORetire actor) tagR marked (MoreTransitions (Fired ne ke (ORemove actor) tagU removed) NoTransitions)
      (WordStep (ORemove actor) tagU removed NoTransitions WordEnd))
