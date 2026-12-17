module DGamma.AllPremiseTape

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import Data.Maybe
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

public export
W : Type
W = SystemState Nat () (const ()) () Void

public export
Actor : Type
Actor = Fiber Nat () (const ()) () Void

public export
Cmd : Type
Cmd = Action Nat () (const ()) () Void

public export
names : DecEq Nat
names = %search

public export
keys : DecEq ()
keys = %search

public export
keySpec : CoeffectSpec ()
keySpec = MkCoeffectSpec [()] (UniqueCons (\p => absurd p) UniqueNil)

public export
keyRow : OwnedTable () (const ()) keySpec
keyRow = MkOwnedTable
  (MkCoeffectContext [Bind () ()] (UniqueCons (\p => absurd p) UniqueNil))
  (\_, p => p)

||| Both nonempty programs have one total stage, over no dependencies.
||| The provider installs a singleton binding; the registrar installs an
||| empty row. The actual yielded inverse restores the captured input.
public export
installStep : {spec : CoeffectSpec ()} -> Maybe Nat -> OwnedTable () (const ()) spec ->
  StepEffect () (const ()) () Void [] spec
installStep {spec} tag table = MkStepEffect tag
  (\NoDepValues, before => Right (MkLocalState () table, const before))
  (\NoDepValues, before, after, inverse, returned, canonical =>
    replace {p = \outcome => case outcome of
      Left _ => Unit
      Right (next, undo) => undo (normalizeLocal spec next) = before}
      returned Refl)

public export
provider : Component () (const ()) () Void
provider = MkComponent emptySpec keySpec [installStep Nothing keyRow]

||| C's lifecycle commits P's actual binding even though it has no callback.
||| A callback depending on that binding would not commute with the provider's
||| row reset at arbitrary effect origins, where the binding need not exist.
public export
consumer : Component () (const ()) () Void
consumer = MkComponent keySpec emptySpec []

public export
registrar : Component () (const ()) () Void
registrar = MkComponent emptySpec emptySpec [installStep (Just 0) emptyOwned]

public export
child : Component () (const ()) () Void
child = MkComponent emptySpec emptySpec []

public export
cut0 : W
cut0 = MkSystemState () emptyContext

0 observeChecked : (action : Cmd) -> (tag : RuleTag) -> (before, after : W) ->
  applyAction @{names} @{keys} action before = Just (tag, after) ->
  registryWellFormed @{names} @{keys} after = True ->
  checkedApplyAction @{names} @{keys} action before = Just (tag, after)
observeChecked action tag before after applied wf = rewrite applied in rewrite wf in Refl

public export
pUndo : LocalState () (const ()) () keySpec -> LocalState () (const ()) () keySpec
pUndo = pushLocalUndo @{keys} keySpec id
  (const (MkLocalState () (restrictOwnedPreservingOrder @{keys} keySpec emptyContext)))

public export
rUndo : LocalState () (const ()) () emptySpec -> LocalState () (const ()) () emptySpec
rUndo = pushLocalUndo @{keys} emptySpec id
  (const (MkLocalState () (restrictOwnedPreservingOrder @{keys} emptySpec emptyContext)))

public export
p0 : Actor
p0 = freshFiber provider Root

public export
c0 : Actor
c0 = freshFiber consumer Root

public export
r0 : Actor
r0 = freshFiber registrar Root

public export
j0 : Actor
j0 = freshFiber child (ChildOf 2)

public export
pRun : Actor
pRun = setFiberLifecycle p0 (Reloading (componentProgram provider) id EmptyView)

public export
pActive : Actor
pActive = setFiberRuntime pRun keyRow (Active pUndo EmptyView)

public export
cRun : Actor
cRun = setFiberLifecycle c0 (Reloading [] id (ProviderView 0 EmptyView))

public export
cActive : Actor
cActive = setFiberLifecycle cRun (Active id (ProviderView 0 EmptyView))

public export
rRun : Actor
rRun = setFiberLifecycle r0 (Reloading (componentProgram registrar) id EmptyView)

public export
rActive : Actor
rActive = setFiberRuntime rRun emptyOwned (Active rUndo EmptyView)

public export
jRet : Actor
jRet = retireFiber j0

public export
pRet : Actor
pRet = retireFiber pActive

public export
rRet : Actor
rRet = retireFiber rActive

public export
cLeave : Actor
cLeave = setFiberLifecycle cActive (Unloading id (ProviderView 0 EmptyView) Nothing)

public export
rLeave : Actor
rLeave = setFiberLifecycle rRet (Unloading rUndo EmptyView Nothing)

public export
pLeave : Actor
pLeave = setFiberLifecycle pRet (Unloading pUndo EmptyView Nothing)

public export
rEnd : Actor
rEnd = setFiberRuntime rLeave (localTable (rUndo (MkLocalState () (restrictOwnedPreservingOrder @{keys} emptySpec emptyContext)))) (Inactive Nothing)

public export
cEnd : Actor
cEnd = setFiberRuntime cLeave (restrictOwnedPreservingOrder @{keys} emptySpec emptyContext) (Inactive Nothing)

public export
pEnd : Actor
pEnd = setFiberRuntime pLeave (localTable (pUndo (MkLocalState () (restrictOwnedPreservingOrder @{keys} keySpec (ownedValues keyRow))))) (Inactive Nothing)

public export
cut1 : W
cut1 = MkSystemState () (insertBinding @{names} 0 p0 (registry cut0) Refl)

export
0 edge0Checked : checkedApplyAction @{names} @{keys} (OInsert 0 Root provider) cut0 = Just (OInsertTag, cut1)
edge0Checked = observeChecked (OInsert 0 Root provider) OInsertTag cut0 cut1 Refl Refl

public export
0 edge0 : Transition cut0 cut1
edge0 = Fired {before = cut0} {afterState = cut1} names keys (OInsert 0 Root provider) OInsertTag edge0Checked

public export
cut2 : W
cut2 = MkSystemState () (insertBinding @{names} 1 c0 (registry cut1) Refl)

export
0 edge1Checked : checkedApplyAction @{names} @{keys} (OInsert 1 Root consumer) cut1 = Just (OInsertTag, cut2)
edge1Checked = observeChecked (OInsert 1 Root consumer) OInsertTag cut1 cut2 Refl Refl

public export
0 edge1 : Transition cut1 cut2
edge1 = Fired {before = cut1} {afterState = cut2} names keys (OInsert 1 Root consumer) OInsertTag edge1Checked

public export
cut3 : W
cut3 = MkSystemState () (insertBinding @{names} 2 r0 (registry cut2) Refl)

export
0 edge2Checked : checkedApplyAction @{names} @{keys} (OInsert 2 Root registrar) cut2 = Just (OInsertTag, cut3)
edge2Checked = observeChecked (OInsert 2 Root registrar) OInsertTag cut2 cut3 Refl Refl

public export
0 edge2 : Transition cut2 cut3
edge2 = Fired {before = cut2} {afterState = cut3} names keys (OInsert 2 Root registrar) OInsertTag edge2Checked

public export
roots : Actor -> Actor -> Actor -> W
roots p c r = MkSystemState () (MkCoeffectContext {key = Nat} [Bind 2 r, Bind 1 c, Bind 0 p]
  (uniqueBindings (registry cut3)))

public export
cut4 : W
cut4 = roots pRun c0 r0

export
0 edge3Checked : checkedApplyAction @{names} @{keys} (LBegin 0) cut3 = Just (LBeginTag, cut4)
edge3Checked = observeChecked (LBegin 0) LBeginTag cut3 cut4 Refl Refl

public export
0 edge3 : Transition cut3 cut4
edge3 = Fired {before = cut3} {afterState = cut4} names keys (LBegin 0) LBeginTag edge3Checked

public export
cut5 : W
cut5 = roots pActive c0 r0

export
0 edge4Checked : checkedApplyAction @{names} @{keys} (LAdvance 0) cut4 = Just (LFinishTag, cut5)
edge4Checked = observeChecked (LAdvance 0) LFinishTag cut4 cut5 Refl Refl

public export
0 edge4 : Transition cut4 cut5
edge4 = Fired {before = cut4} {afterState = cut5} names keys (LAdvance 0) LFinishTag edge4Checked

public export
cut6 : W
cut6 = roots pActive cRun r0

export
0 edge5Checked : checkedApplyAction @{names} @{keys} (LBegin 1) cut5 = Just (LBeginTag, cut6)
edge5Checked = observeChecked (LBegin 1) LBeginTag cut5 cut6 Refl Refl

public export
0 edge5 : Transition cut5 cut6
edge5 = Fired {before = cut5} {afterState = cut6} names keys (LBegin 1) LBeginTag edge5Checked

public export
cut7 : W
cut7 = roots pActive cActive r0

export
0 edge6Checked : checkedApplyAction @{names} @{keys} (LAdvance 1) cut6 = Just (LFinishTag, cut7)
edge6Checked = observeChecked (LAdvance 1) LFinishTag cut6 cut7 Refl Refl

public export
0 edge6 : Transition cut6 cut7
edge6 = Fired {before = cut6} {afterState = cut7} names keys (LAdvance 1) LFinishTag edge6Checked

public export
cut8 : W
cut8 = roots pActive cActive rRun

export
0 edge7Checked : checkedApplyAction @{names} @{keys} (LBegin 2) cut7 = Just (LBeginTag, cut8)
edge7Checked = observeChecked (LBegin 2) LBeginTag cut7 cut8 Refl Refl

public export
0 edge7 : Transition cut7 cut8
edge7 = Fired {before = cut7} {afterState = cut8} names keys (LBegin 2) LBeginTag edge7Checked

public export
cut9 : W
cut9 = MkSystemState () (insertBinding @{names} 3 j0 (registry cut8) Refl)

export
0 edge8Checked : checkedApplyAction @{names} @{keys} (OInsert 3 (ChildOf 2) child) cut8 = Just (OInsertTag, cut9)
edge8Checked = observeChecked (OInsert 3 (ChildOf 2) child) OInsertTag cut8 cut9 Refl Refl

public export
0 edge8 : Transition cut8 cut9
edge8 = Fired {before = cut8} {afterState = cut9} names keys (OInsert 3 (ChildOf 2) child) OInsertTag edge8Checked

public export
family : Actor -> Actor -> Actor -> Actor -> W
family p c r j = MkSystemState () (MkCoeffectContext {key = Nat} [Bind 3 j, Bind 2 r, Bind 1 c, Bind 0 p]
  (uniqueBindings (registry cut9)))

public export
cut10 : W
cut10 = family pActive cActive rActive j0

export
0 edge9Checked : checkedApplyAction @{names} @{keys} (LAdvance 2) cut9 = Just (LFinishTag, cut10)
edge9Checked = observeChecked (LAdvance 2) LFinishTag cut9 cut10 Refl Refl

public export
0 edge9 : Transition cut9 cut10
edge9 = Fired {before = cut9} {afterState = cut10} names keys (LAdvance 2) LFinishTag edge9Checked

public export
cut11 : W
cut11 = family pActive cActive rActive jRet

export
0 edge10Checked : checkedApplyAction @{names} @{keys} (ORetire 3) cut10 = Just (ORetireTag, cut11)
edge10Checked = observeChecked (ORetire 3) ORetireTag cut10 cut11 Refl Refl

public export
0 edge10 : Transition cut10 cut11
edge10 = Fired {before = cut10} {afterState = cut11} names keys (ORetire 3) ORetireTag edge10Checked

public export
cut12 : W
cut12 = family pRet cActive rActive jRet

export
0 edge11Checked : checkedApplyAction @{names} @{keys} (ORetire 0) cut11 = Just (ORetireTag, cut12)
edge11Checked = observeChecked (ORetire 0) ORetireTag cut11 cut12 Refl Refl

public export
0 edge11 : Transition cut11 cut12
edge11 = Fired {before = cut11} {afterState = cut12} names keys (ORetire 0) ORetireTag edge11Checked

public export
cut13 : W
cut13 = family pRet cActive rRet jRet

export
0 edge12Checked : checkedApplyAction @{names} @{keys} (ORetire 2) cut12 = Just (ORetireTag, cut13)
edge12Checked = observeChecked (ORetire 2) ORetireTag cut12 cut13 Refl Refl

public export
0 edge12 : Transition cut12 cut13
edge12 = Fired {before = cut12} {afterState = cut13} names keys (ORetire 2) ORetireTag edge12Checked

public export
cut14 : W
cut14 = family pLeave cActive rRet jRet

export
0 edge13Checked : checkedApplyAction @{names} @{keys} (LLeave 0) cut13 = Just (LLeaveTag, cut14)
edge13Checked = observeChecked (LLeave 0) LLeaveTag cut13 cut14 Refl Refl

public export
0 edge13 : Transition cut13 cut14
edge13 = Fired {before = cut13} {afterState = cut14} names keys (LLeave 0) LLeaveTag edge13Checked

public export
cut15 : W
cut15 = family pLeave cLeave rRet jRet

export
0 edge14Checked : checkedApplyAction @{names} @{keys} (LLeave 1) cut14 = Just (LLeaveTag, cut15)
edge14Checked = observeChecked (LLeave 1) LLeaveTag cut14 cut15 Refl Refl

public export
0 edge14 : Transition cut14 cut15
edge14 = Fired {before = cut14} {afterState = cut15} names keys (LLeave 1) LLeaveTag edge14Checked

public export
cut16 : W
cut16 = family pLeave cLeave rLeave jRet

export
0 edge15Checked : checkedApplyAction @{names} @{keys} (LLeave 2) cut15 = Just (LLeaveTag, cut16)
edge15Checked = observeChecked (LLeave 2) LLeaveTag cut15 cut16 Refl Refl

public export
0 edge15 : Transition cut15 cut16
edge15 = Fired {before = cut15} {afterState = cut16} names keys (LLeave 2) LLeaveTag edge15Checked

public export
cut17 : W
cut17 = family pLeave cLeave rEnd jRet

export
0 edge16Checked : checkedApplyAction @{names} @{keys} (LUnload 2) cut16 = Just (LUnloadTag, cut17)
edge16Checked = observeChecked (LUnload 2) LUnloadTag cut16 cut17 Refl Refl

public export
0 edge16 : Transition cut16 cut17
edge16 = Fired {before = cut16} {afterState = cut17} names keys (LUnload 2) LUnloadTag edge16Checked

public export
cut18 : W
cut18 = family pLeave cEnd rEnd jRet

export
0 edge17Checked : checkedApplyAction @{names} @{keys} (LUnload 1) cut17 = Just (LUnloadTag, cut18)
edge17Checked = observeChecked (LUnload 1) LUnloadTag cut17 cut18 Refl Refl

public export
0 edge17 : Transition cut17 cut18
edge17 = Fired {before = cut17} {afterState = cut18} names keys (LUnload 1) LUnloadTag edge17Checked

public export
cut19 : W
cut19 = family pEnd cEnd rEnd jRet

export
0 edge18Checked : checkedApplyAction @{names} @{keys} (LUnload 0) cut18 = Just (LUnloadTag, cut19)
edge18Checked = observeChecked (LUnload 0) LUnloadTag cut18 cut19 Refl Refl

public export
0 edge18 : Transition cut18 cut19
edge18 = Fired {before = cut18} {afterState = cut19} names keys (LUnload 0) LUnloadTag edge18Checked

public export
otherCut15 : W
otherCut15 = family pLeave cActive rLeave jRet

export
0 otherEdge14Checked : checkedApplyAction @{names} @{keys} (LLeave 2) cut14 = Just (LLeaveTag, otherCut15)
otherEdge14Checked = observeChecked (LLeave 2) LLeaveTag cut14 otherCut15 Refl Refl

public export
0 otherEdge14 : Transition cut14 otherCut15
otherEdge14 = Fired {before = cut14} {afterState = otherCut15} names keys (LLeave 2) LLeaveTag otherEdge14Checked

export
0 otherEdge15Checked : checkedApplyAction @{names} @{keys} (LLeave 1) otherCut15 = Just (LLeaveTag, cut16)
otherEdge15Checked = observeChecked (LLeave 1) LLeaveTag otherCut15 cut16 Refl Refl

public export
0 otherEdge15 : Transition otherCut15 cut16
otherEdge15 = Fired {before = otherCut15} {afterState = cut16} names keys (LLeave 1) LLeaveTag otherEdge15Checked

public export
0 leftTape : Transitions cut0 cut19
leftTape = MoreTransitions edge0 $
  MoreTransitions edge1 $
  MoreTransitions edge2 $
  MoreTransitions edge3 $
  MoreTransitions edge4 $
  MoreTransitions edge5 $
  MoreTransitions edge6 $
  MoreTransitions edge7 $
  MoreTransitions edge8 $
  MoreTransitions edge9 $
  MoreTransitions edge10 $
  MoreTransitions edge11 $
  MoreTransitions edge12 $
  MoreTransitions edge13 $
  MoreTransitions edge14 $
  MoreTransitions edge15 $
  MoreTransitions edge16 $
  MoreTransitions edge17 $
  MoreTransitions edge18 $
  NoTransitions

public export
0 rightTape : Transitions cut0 cut19
rightTape = MoreTransitions edge0 $
  MoreTransitions edge1 $
  MoreTransitions edge2 $
  MoreTransitions edge3 $
  MoreTransitions edge4 $
  MoreTransitions edge5 $
  MoreTransitions edge6 $
  MoreTransitions edge7 $
  MoreTransitions edge8 $
  MoreTransitions edge9 $
  MoreTransitions edge10 $
  MoreTransitions edge11 $
  MoreTransitions edge12 $
  MoreTransitions edge13 $
  MoreTransitions otherEdge14 $
  MoreTransitions otherEdge15 $
  MoreTransitions edge16 $
  MoreTransitions edge17 $
  MoreTransitions edge18 $
  NoTransitions
