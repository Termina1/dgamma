module DGamma.CP5CanonicalPacketIdentity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

private
0 identicalProof : {a : Type} -> {x, y : a} -> (0 first, second : x = y) -> first = second
identicalProof Refl Refl = Refl

private
data SiteInTape : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> Transitions first final -> Nat -> Type where
  TapeHead : {name, key, world, error : Type} -> {value : key -> Type} ->
    {first, middle, final : SystemState name key value world error} -> {edge : Transition first middle} ->
    {tail : Transitions middle final} -> SiteInTape (MoreTransitions edge tail) Z
  TapeTail : {name, key, world, error : Type} -> {value : key -> Type} ->
    {first, middle, final : SystemState name key value world error} -> {edge : Transition first middle} ->
    {tail : Transitions middle final} -> {site : Nat} -> SiteInTape tail site -> SiteInTape (MoreTransitions edge tail) (S site)

private
0 siteIsUnique : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {tape : Transitions first final} -> {site : Nat} ->
  (x, y : SiteInTape tape site) -> x = y
siteIsUnique TapeHead TapeHead = Refl
siteIsUnique (TapeTail before) (TapeTail afterState) = cong TapeTail (siteIsUnique before afterState)

private
0 prependTapeLocation : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, final : SystemState name key value world error} -> (edge : Transition first middle) -> {tail : Transitions middle final} ->
  {label : Action name key value world error} -> LocatedActionOccurrence label tail -> LocatedActionOccurrence label (MoreTransitions edge tail)
prependTapeLocation edge (MkLocatedActionOccurrence before afterState past hit future shaped exact) =
  MkLocatedActionOccurrence before afterState (MoreTransitions edge past) hit future shaped (cong (MoreTransitions edge) exact)

private
0 prependPacked : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, final : SystemState name key value world error} -> (edge : Transition first middle) -> {tail : Transitions middle final} ->
  (label : Action name key value world error ** LocatedActionOccurrence label tail) ->
  (label : Action name key value world error ** LocatedActionOccurrence label (MoreTransitions edge tail))
prependPacked edge (label ** hit) = (label ** prependTapeLocation edge hit)

private
0 locationAtSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {tape : Transitions first final} -> {site : Nat} -> SiteInTape tape site ->
  (action : Action name key value world error ** LocatedActionOccurrence action tape)
locationAtSite (TapeHead {edge} {tail}) = (transitionAction edge ** MkLocatedActionOccurrence _ _ NoTransitions edge tail Refl Refl)
locationAtSite (TapeTail {edge} later) = prependPacked edge (locationAtSite later)

private
0 siteAtSplit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, before, afterState, final : SystemState name key value world error} -> (prior : Transitions first before) ->
  (edge : Transition before afterState) -> (tail : Transitions afterState final) ->
  SiteInTape (appendTransitions prior (MoreTransitions edge tail)) (transitionCount prior)
siteAtSplit NoTransitions edge tail = TapeHead
siteAtSplit (MoreTransitions _ rest) edge tail = TapeTail (siteAtSplit rest edge tail)

private
0 siteAtLocation : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {tape : Transitions first final} ->
  {label : Action name key value world error} -> (hit : LocatedActionOccurrence label tape) -> SiteInTape tape (locatedActionOrdinal hit)
siteAtLocation (MkLocatedActionOccurrence before afterState prior edge rest shape exact) =
  replace {p = \run => SiteInTape run (transitionCount prior)} exact (siteAtSplit prior edge rest)

private
0 siteLocationOfSplit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, before, afterState, final : SystemState name key value world error} -> (prior : Transitions first before) ->
  (edge : Transition before afterState) -> (tail : Transitions afterState final) ->
  locationAtSite (siteAtSplit prior edge tail) = (transitionAction edge ** MkLocatedActionOccurrence before afterState prior edge tail Refl Refl)
siteLocationOfSplit NoTransitions edge tail = Refl
siteLocationOfSplit (MoreTransitions front prior) edge tail =
  cong (prependPacked front) (siteLocationOfSplit prior edge tail)

private
0 locationFromOwnSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {tape : Transitions first final} ->
  {label : Action name key value world error} -> (hit : LocatedActionOccurrence label tape) -> locationAtSite (siteAtLocation hit) = (label ** hit)
locationFromOwnSite (MkLocatedActionOccurrence before afterState prior edge rest Refl Refl) = siteLocationOfSplit prior edge rest

private
0 transportSiteIndex : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {tape : Transitions first final} -> {i, j : Nat} ->
  (same : i = j) -> (site : SiteInTape tape i) -> locationAtSite (replace {p = SiteInTape tape} same site) = locationAtSite site
transportSiteIndex Refl site = Refl

||| Physical ordinal fixes the actual split, not merely the observed label.
||| This makes A9's ordinal-based inverse laws genuinely injective on its
||| located occurrence packets, including repeated identical retire labels.
export
0 locatedTapeSiteUnique : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {tape : Transitions first final} ->
  {labelL, labelR : Action name key value world error} -> (x : LocatedActionOccurrence labelL tape) -> (y : LocatedActionOccurrence labelR tape) ->
  locatedActionOrdinal x = locatedActionOrdinal y ->
  the (action : Action name key value world error ** LocatedActionOccurrence action tape) (labelL ** x) = (labelR ** y)
locatedTapeSiteUnique {tape} x y equal = trans (sym (locationFromOwnSite x))
  (trans (sym (transportSiteIndex equal (siteAtLocation x))) (trans (cong locationAtSite
    (siteIsUnique (replace {p = SiteInTape tape} equal (siteAtLocation x)) (siteAtLocation y))) (locationFromOwnSite y)))

private
0 generationScanResultUnique : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {first, final : SystemState name key value world error} -> {trace : Transitions first final} ->
  {site : Nat} -> {live : GenerationEnvironment name} -> {atL, atR : Nat} -> {liveL, liveR : GenerationEnvironment name} ->
  (x : GenerationTraceScan ne site live trace atL liveL) -> (y : GenerationTraceScan ne site live trace atR liveR) ->
  the (at : Nat ** env : GenerationEnvironment name ** GenerationTraceScan ne site live trace at env) (atL ** liveL ** x) =
    (atR ** liveR ** y)
generationScanResultUnique GenerationTraceScanEnd GenerationTraceScanEnd = Refl
generationScanResultUnique (GenerationTraceScanStep edge rest scanL) (GenerationTraceScanStep edge rest scanR) =
  cong (\(n ** env ** child) => (n ** env ** GenerationTraceScanStep edge rest child)) (generationScanResultUnique scanL scanR)

private
0 actionPinsGeneratedKind : {name, key, world, error : Type} -> {value : key -> Type} ->
  (kl, kr : Bool) -> (a, b : name) -> generatedOrchestrationAction name key world error value kl a =
  generatedOrchestrationAction name key world error value kr b -> (kl = kr, a = b)
actionPinsGeneratedKind False False a b same = (Refl, cong actionOwner same)
actionPinsGeneratedKind False True a b Refl impossible
actionPinsGeneratedKind True False a b Refl impossible
actionPinsGeneratedKind True True a b same = (Refl, cong actionOwner same)

private
0 locatedSameLabel : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {tape : Transitions first final} ->
  {action : Action name key value world error} -> (x, y : LocatedActionOccurrence action tape) ->
  the (label : Action name key value world error ** LocatedActionOccurrence label tape) (action ** x) = (action ** y) -> x = y
locatedSameLabel x x Refl = Refl

private
0 hitSamePacket : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (actor : name) -> (kind : Bool) -> (hit : LocatedActionOccurrence (generatedOrchestrationAction name key world error value kind actor) tape) ->
  (fiberL, fiberR : Fiber name key value world error) -> (parentL, parentR : name) ->
  (0 foundL : lookupFiber @{ne} actor (registry (actionBeforeState hit)) = Just fiberL) ->
  (0 foundR : lookupFiber @{ne} actor (registry (actionBeforeState hit)) = Just fiberR) ->
  (0 parentEqL : fiberParent fiberL = ChildOf parentL) -> (0 parentEqR : fiberParent fiberR = ChildOf parentR) ->
  (siteL, siteR : Nat) -> (liveL, liveR : GenerationEnvironment name) ->
  (scannedL : GenerationTraceScan ne 0 [] (beforeActionOccurrence hit) siteL liveL) ->
  (scannedR : GenerationTraceScan ne 0 [] (beforeActionOccurrence hit) siteR liveR) ->
  (currentL, currentR : RegistrationGeneration name) ->
  (0 knownL : lookupCurrentGeneration @{ne} actor liveL = Just currentL) ->
  (0 knownR : lookupCurrentGeneration @{ne} actor liveR = Just currentR) ->
  the (LocatedGeneratedOrchestration name key world error value ne tape)
    (MkLocatedGeneratedOrchestration actor kind hit fiberL parentL foundL parentEqL siteL liveL scannedL currentL knownL) =
    MkLocatedGeneratedOrchestration actor kind hit fiberR parentR foundR parentEqR siteR liveR scannedR currentR knownR
hitSamePacket {name} {key} {world} {error} {value} {ne} {tape} actor kind hit fiberL fiberR parentL parentR foundL foundR parentEqL parentEqR
    siteL siteR liveL liveR scannedL scannedR currentL currentR knownL knownR =
  alignFiber fiberR (justInjective (trans (sym foundL) foundR)) foundR parentEqR
  where
    0 alignFiber : (fiber : Fiber name key value world error) -> fiberL = fiber ->
      (0 found : lookupFiber @{ne} actor (registry (actionBeforeState hit)) = Just fiber) ->
      (0 parentExact : fiberParent fiber = ChildOf parentR) ->
      the (LocatedGeneratedOrchestration name key world error value ne tape)
        (MkLocatedGeneratedOrchestration actor kind hit fiberL parentL foundL parentEqL siteL liveL scannedL currentL knownL) =
        MkLocatedGeneratedOrchestration actor kind hit fiber parentR found parentExact siteR liveR scannedR currentR knownR
    alignFiber _ Refl found parentExact = alignParent parentR (takeParent (trans (sym parentEqL) parentExact)) parentExact
      where
        0 takeParent : {a, b : name} -> ChildOf a = ChildOf b -> a = b
        takeParent Refl = Refl

        0 alignParent : (parent : name) -> parentL = parent -> (0 parentExact : fiberParent fiberL = ChildOf parent) ->
          the (LocatedGeneratedOrchestration name key world error value ne tape)
            (MkLocatedGeneratedOrchestration actor kind hit fiberL parentL foundL parentEqL siteL liveL scannedL currentL knownL) =
            MkLocatedGeneratedOrchestration actor kind hit fiberL parent found parentExact siteR liveR scannedR currentR knownR
        alignParent _ Refl parentExact = alignScan (siteR ** liveR ** scannedR) (generationScanResultUnique scannedL scannedR) knownR
          where
            0 alignScan : (packet : (site : Nat ** env : GenerationEnvironment name ** GenerationTraceScan ne 0 [] (beforeActionOccurrence hit) site env)) ->
              (siteL ** liveL ** scannedL) = packet -> (0 currentExact : lookupCurrentGeneration @{ne} actor (DPair.fst (DPair.snd packet)) = Just currentR) ->
              the (LocatedGeneratedOrchestration name key world error value ne tape)
                (MkLocatedGeneratedOrchestration actor kind hit fiberL parentL foundL parentEqL siteL liveL scannedL currentL knownL) =
                MkLocatedGeneratedOrchestration actor kind hit fiberL parentL found parentExact (DPair.fst packet) (DPair.fst (DPair.snd packet))
                  (DPair.snd (DPair.snd packet)) currentR currentExact
            alignScan _ Refl currentExact = alignCurrent currentR (justInjective (trans (sym knownL) currentExact)) currentExact
              where
                0 alignCurrent : (current : RegistrationGeneration name) -> currentL = current ->
                  (0 currentExact : lookupCurrentGeneration @{ne} actor liveL = Just current) ->
                  the (LocatedGeneratedOrchestration name key world error value ne tape)
                    (MkLocatedGeneratedOrchestration actor kind hit fiberL parentL foundL parentEqL siteL liveL scannedL currentL knownL) =
                    MkLocatedGeneratedOrchestration actor kind hit fiberL parentL found parentExact siteL liveL scannedL current currentExact
                alignCurrent _ Refl currentExact =
                  rewrite identicalProof foundL found in rewrite identicalProof parentEqL parentExact in rewrite identicalProof knownL currentExact in Refl

||| Native control packets have no extra proof-token multiplicity. Their
||| authenticated occurrence, live scan, generation and parent are all fixed
||| by the one physical ordinal on a fixed tape.
export
0 generatedControlPacketUnique : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (x, y : LocatedGeneratedOrchestration name key world error value ne tape) ->
  locatedActionOrdinal (generatedOccurrence x) = locatedActionOrdinal (generatedOccurrence y) -> x = y
generatedControlPacketUnique {name} {key} {world} {error} {value} {ne} {tape}
    (MkLocatedGeneratedOrchestration a k hitA fA pA foundA parentA siteA liveA scanA curA currentA)
    (MkLocatedGeneratedOrchestration b l hitB fB pB foundB parentB siteB liveB scanB curB currentB) same =
  alignShape l b (actionPinsGeneratedKind k l a b (cong DPair.fst (locatedTapeSiteUnique hitA hitB same)))
    hitB fB pB foundB parentB siteB liveB scanB curB currentB same
  where
    0 alignShape : (kind : Bool) -> (actor : name) -> (k = kind, a = actor) ->
      (hit : LocatedActionOccurrence (generatedOrchestrationAction name key world error value kind actor) tape) ->
      (fiber : Fiber name key value world error) -> (parent : name) ->
      (0 found : lookupFiber @{ne} actor (registry (actionBeforeState hit)) = Just fiber) ->
      (0 parentExact : fiberParent fiber = ChildOf parent) ->
      (site : Nat) -> (live : GenerationEnvironment name) -> (scan : GenerationTraceScan ne 0 [] (beforeActionOccurrence hit) site live) ->
      (current : RegistrationGeneration name) -> (0 currentExact : lookupCurrentGeneration @{ne} actor live = Just current) ->
      locatedActionOrdinal hitA = locatedActionOrdinal hit ->
      MkLocatedGeneratedOrchestration a k hitA fA pA foundA parentA siteA liveA scanA curA currentA =
        MkLocatedGeneratedOrchestration actor kind hit fiber parent found parentExact site live scan current currentExact
    alignShape _ _ (Refl, Refl) hit fiber parent found parentExact site live scan current currentExact same =
      alignHit hit (locatedSameLabel hitA hit (locatedTapeSiteUnique hitA hit same)) found scan
      where
        0 alignHit : (hit : LocatedActionOccurrence (generatedOrchestrationAction name key world error value k a) tape) -> hitA = hit ->
          (0 found : lookupFiber @{ne} a (registry (actionBeforeState hit)) = Just fiber) ->
          (scan : GenerationTraceScan ne 0 [] (beforeActionOccurrence hit) site live) ->
          MkLocatedGeneratedOrchestration a k hitA fA pA foundA parentA siteA liveA scanA curA currentA =
            MkLocatedGeneratedOrchestration a k hit fiber parent found parentExact site live scan current currentExact
        alignHit _ Refl found scan = hitSamePacket a k hitA fA fiber pA parent foundA found parentA parentExact siteA site liveA live scanA scan curA current currentA currentExact
