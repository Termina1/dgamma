module DGamma.CP5CanonicalIndependentEdges

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCompleteProjection
import DGamma.CP5CanonicalIndependentCells
import DGamma.CP5CanonicalIndependentNames
import DGamma.CP5CanonicalLogicalSites
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalPhysicalClasses
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalReverseInputs
import DGamma.CP5CanonicalStableRenaming
import DGamma.CP5CanonicalStableSiblingTransport
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.Metatheory
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

private
0 sameNameUnderMap : {name : Type} -> (ne : DecEq name) -> (chi : NameBijection name) -> (x, y : name) ->
  sameName ne x y = sameName ne (renameForward chi x) (renameForward chi y)
sameNameUnderMap ne chi x y with (decEq @{ne} x y)
  sameNameUnderMap ne chi x y | Yes exact with (decEq @{ne} (renameForward chi x) (renameForward chi y))
    sameNameUnderMap ne chi x y | Yes exact | Yes _ = Refl
    sameNameUnderMap ne chi x y | Yes exact | No reject = void (reject (cong (renameForward chi) exact))
  sameNameUnderMap ne chi x y | No reject with (decEq @{ne} (renameForward chi x) (renameForward chi y))
    sameNameUnderMap ne chi x y | No reject | Yes exact = void (reject (trans (sym (renameLeftInverse chi x))
      (trans (cong (renameBackward chi) exact) (renameLeftInverse chi y))))
    sameNameUnderMap ne chi x y | No reject | No _ = Refl

private
0 renamedActionOwner : {name, key, world, error : Type} -> {value : key -> Type} -> (chi : NameBijection name) ->
  (action : Action name key value world error) -> actionOwner (renamedGuardAction chi action) = renameForward chi (actionOwner action)
renamedActionOwner chi (OInsert _ Root _) = Refl
renamedActionOwner chi (OInsert _ (ChildOf _) _) = Refl
renamedActionOwner chi (ORetire _) = Refl
renamedActionOwner chi (ORemove _) = Refl
renamedActionOwner chi (LBegin _) = Refl
renamedActionOwner chi (LAdvance _) = Refl
renamedActionOwner chi (LDivert _) = Refl
renamedActionOwner chi (LLeave _) = Refl
renamedActionOwner chi (LUnload _) = Refl

private
0 scopeUnderMap : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (chi : NameBijection name) -> (a, b : Action name key value world error) ->
  birthScope ne a b = birthScope ne (renamedGuardAction chi a) (renamedGuardAction chi b)
scopeUnderMap ne chi (ORetire _) _ = Refl
scopeUnderMap ne chi (ORemove _) _ = Refl
scopeUnderMap ne chi (LBegin _) _ = Refl
scopeUnderMap ne chi (LAdvance _) _ = Refl
scopeUnderMap ne chi (LDivert _) _ = Refl
scopeUnderMap ne chi (LLeave _) _ = Refl
scopeUnderMap ne chi (LUnload _) _ = Refl
scopeUnderMap ne chi (OInsert n p c) b = following b
  where
    0 firstName : actionOwner (renamedGuardAction chi (OInsert n p c)) = renameForward chi n
    firstName = renamedActionOwner chi (OInsert n p c)

    0 afterInsertion : (n : name) -> (p : Parent name) -> (b : Action name key value world error) ->
      birthScope ne (OInsert n p c) b = birthScope ne (renamedGuardAction chi (OInsert n p c)) (renamedGuardAction chi b)
    afterInsertion n Root (OInsert _ Root _) = Refl
    afterInsertion n Root (OInsert _ (ChildOf owner) _) = sameNameUnderMap ne chi n owner
    afterInsertion n Root (ORetire owner) = sameNameUnderMap ne chi n owner
    afterInsertion n Root (ORemove owner) = sameNameUnderMap ne chi n owner
    afterInsertion n Root (LBegin owner) = sameNameUnderMap ne chi n owner
    afterInsertion n Root (LAdvance owner) = sameNameUnderMap ne chi n owner
    afterInsertion n Root (LDivert owner) = sameNameUnderMap ne chi n owner
    afterInsertion n Root (LLeave owner) = sameNameUnderMap ne chi n owner
    afterInsertion n Root (LUnload owner) = sameNameUnderMap ne chi n owner
    afterInsertion n (ChildOf p) (OInsert _ Root _) = Refl
    afterInsertion n (ChildOf p) (OInsert _ (ChildOf owner) _) = sameNameUnderMap ne chi n owner
    afterInsertion n (ChildOf p) (ORetire owner) = sameNameUnderMap ne chi n owner
    afterInsertion n (ChildOf p) (ORemove owner) = sameNameUnderMap ne chi n owner
    afterInsertion n (ChildOf p) (LBegin owner) = sameNameUnderMap ne chi n owner
    afterInsertion n (ChildOf p) (LAdvance owner) = sameNameUnderMap ne chi n owner
    afterInsertion n (ChildOf p) (LDivert owner) = sameNameUnderMap ne chi n owner
    afterInsertion n (ChildOf p) (LLeave owner) = sameNameUnderMap ne chi n owner
    afterInsertion n (ChildOf p) (LUnload owner) = sameNameUnderMap ne chi n owner

    0 following : (b : Action name key value world error) ->
      birthScope ne (OInsert n p c) b = birthScope ne (renamedGuardAction chi (OInsert n p c)) (renamedGuardAction chi b)
    following = afterInsertion n p

private
roleCode : {name : Type} -> SlotRole name -> Nat
roleCode RootInputSlot = 0
roleCode (RegistrationSlot _ _) = 1
roleCode GeneratedControlSlot = 2
roleCode (ActivationSlot _) = 3

private
classRoleCode : {name : Type} -> DecodeClass name -> Nat
classRoleCode (0, _) = 0
classRoleCode (1, _) = 1
classRoleCode (4, _) = 3
classRoleCode _ = 2

private
0 roleCodeRenamed : {name : Type} -> (chi : NameBijection name) -> (group : DecodeClass name) ->
  classRoleCode (renamedInputClass chi group) = classRoleCode group
roleCodeRenamed _ (0, _) = Refl
roleCodeRenamed _ (1, _) = Refl
roleCodeRenamed _ (2, _) = Refl
roleCodeRenamed _ (3, _) = Refl
roleCodeRenamed _ (4, _) = Refl
roleCodeRenamed _ (S (S (S (S (S _)))), _) = Refl

private
0 roleCodeReadsClass : {name, key, world, error : Type} -> {value : key -> Type} ->
  {roots : List (Action name key value world error)} -> (slot : GuardSlot name key world error value) ->
  NativeRosterShape roots (slotRole slot) (slotAction slot) -> roleCode (slotRole slot) = classRoleCode (classifySlot slot)
roleCodeReadsClass (MkGuardSlot RootInputSlot _ _) (NativeRootSlot _) = Refl
roleCodeReadsClass (MkGuardSlot GeneratedControlSlot _ (ORetire _)) NativeRetireSlot = Refl
roleCodeReadsClass (MkGuardSlot GeneratedControlSlot _ (ORemove _)) NativeRemoveSlot = Refl
roleCodeReadsClass (MkGuardSlot (RegistrationSlot _ _) _ (OInsert _ (ChildOf _) _)) NativeBirthSlot = Refl
roleCodeReadsClass (MkGuardSlot (ActivationSlot _) _ (LBegin _)) NativeBeginSlot = Refl
roleCodeReadsClass (MkGuardSlot (ActivationSlot _) _ (LAdvance _)) NativeAdvanceSlot = Refl

private
data MatchedSlotRoles : {name : Type} -> SlotRole name -> SlotRole name -> Type where
  EqualRoots : {name : Type} -> MatchedSlotRoles {name} RootInputSlot RootInputSlot
  EqualControl : {name : Type} -> MatchedSlotRoles {name} GeneratedControlSlot GeneratedControlSlot
  EqualActivation : {name : Type} -> (l, r : Nat) -> MatchedSlotRoles {name} (ActivationSlot l) (ActivationSlot r)
  EqualRegistration : {name : Type} -> (p, q : name) -> (l, r : Nat) -> MatchedSlotRoles (RegistrationSlot p l) (RegistrationSlot q r)

private
0 roleSameness : {name : Type} -> (a, b : SlotRole name) -> roleCode a = roleCode b -> MatchedSlotRoles a b
roleSameness RootInputSlot RootInputSlot _ = EqualRoots
roleSameness RootInputSlot (RegistrationSlot _ _) Refl impossible
roleSameness RootInputSlot GeneratedControlSlot Refl impossible
roleSameness RootInputSlot (ActivationSlot _) Refl impossible
roleSameness (RegistrationSlot _ _) RootInputSlot Refl impossible
roleSameness (RegistrationSlot p l) (RegistrationSlot q r) _ = EqualRegistration p q l r
roleSameness (RegistrationSlot _ _) GeneratedControlSlot Refl impossible
roleSameness (RegistrationSlot _ _) (ActivationSlot _) Refl impossible
roleSameness GeneratedControlSlot RootInputSlot Refl impossible
roleSameness GeneratedControlSlot (RegistrationSlot _ _) Refl impossible
roleSameness GeneratedControlSlot GeneratedControlSlot _ = EqualControl
roleSameness GeneratedControlSlot (ActivationSlot _) Refl impossible
roleSameness (ActivationSlot _) RootInputSlot Refl impossible
roleSameness (ActivationSlot _) (RegistrationSlot _ _) Refl impossible
roleSameness (ActivationSlot _) GeneratedControlSlot Refl impossible
roleSameness (ActivationSlot l) (ActivationSlot r) _ = EqualActivation l r

private
0 readName : {name : Type} -> (ne : DecEq name) -> (x, y : name) -> sameName ne x y = True -> x = y
readName ne x y yes with (decEq @{ne} x y)
  readName ne x y yes | Yes exact = exact
  readName ne x y Refl | No _ impossible

private
0 rootRoleClass : {name, key, world, error : Type} -> {value : key -> Type} ->
  (slot : GuardSlot name key world error value) -> slotRole slot = RootInputSlot -> classifySlot slot = rootClass
rootRoleClass (MkGuardSlot RootInputSlot _ _) _ = Refl
rootRoleClass (MkGuardSlot GeneratedControlSlot _ _) Refl impossible
rootRoleClass (MkGuardSlot (ActivationSlot _) _ _) Refl impossible
rootRoleClass (MkGuardSlot (RegistrationSlot _ _) _ _) Refl impossible

private
0 activationRoleClass : {name, key, world, error : Type} -> {value : key -> Type} ->
  (slot : GuardSlot name key world error value) -> (position : Nat) -> slotRole slot = ActivationSlot position ->
  classifySlot slot = activationClass (actionOwner (slotAction slot))
activationRoleClass (MkGuardSlot (ActivationSlot _) _ _) _ _ = Refl
activationRoleClass (MkGuardSlot RootInputSlot _ _) _ Refl impossible
activationRoleClass (MkGuardSlot GeneratedControlSlot _ _) _ Refl impossible
activationRoleClass (MkGuardSlot (RegistrationSlot _ _) _ _) _ Refl impossible

private
0 eqClassOrder : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  {slots : List (GuardSlot name key world error value)} -> {x, y : GuardSlot name key world error value} -> {i, j : Nat} ->
  (sx : WordSite i slots x) -> (sy : WordSite j slots y) -> classifySlot x = classifySlot y ->
  lt i j = lt (wordCopy (classEquality @{ne}) classifySlot (classifySlot x) sx) (wordCopy (classEquality @{ne}) classifySlot (classifySlot y) sy)
eqClassOrder ne {x} {y} sx sy same = trans (logicalCopyOrder (classEquality @{ne}) classifySlot (classifySlot x) sx sy Refl (sym same))
  (cong (lt (wordCopy (classEquality @{ne}) classifySlot (classifySlot x) sx))
    (cong (\group => wordCopy (classEquality @{ne}) classifySlot group sy) same))

private
0 siteSlotLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  {slots : List (GuardSlot name key world error value)} -> {x : GuardSlot name key world error value} -> {i : Nat} ->
  WordSite i slots x -> slotAt slots i = Just x
siteSlotLookup WordSiteHere = Refl
siteSlotLookup (WordSiteLater later) = siteSlotLookup later

private
0 edgeAtSites : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  {slots : List (GuardSlot name key world error value)} -> {x, y : GuardSlot name key world error value} -> {i, j : Nat} ->
  WordSite i slots x -> WordSite j slots y -> guardRosterEdge ne slots i j =
  ((lt i j && chainRole RootChain (slotRole x) && chainRole RootChain (slotRole y)) ||
    (birthScope ne (slotAction x) (slotAction y) || slotLocalPrecedence ne i j x y (slotRole x) (slotRole y)))
edgeAtSites ne sx sy = rewrite siteSlotLookup sx in rewrite siteSlotLookup sy in Refl

||| Same cut guards in the two independently reconstructed slot layouts.
||| Name scope follows the one tape map; root and program-local order use
||| protected copies, and sibling order uses actual matched parent positions.
export
0 independentRosterPrecedenceAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (rosterL : CommonGuardRoster (reverseOrchestrationInputs inputs)) -> (rosterR : CommonGuardRoster inputs) ->
  (redL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (redR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (tapeMap : StableTapeRenaming inputs (retainedBirthChronologies (orchestrationSlots rosterR))) ->
  {i, j : Nat} -> {x, y : GuardSlot name key world error value} ->
  {sx : WordSite i (commonGuardSlots ne rosterL) x} -> {sy : WordSite j (commonGuardSlots ne rosterL) y} ->
  (px : LogicalSlotPeer ne (tapeNameBijection tapeMap) (commonGuardSlots ne rosterL) (commonGuardSlots ne rosterR) i x sx) ->
  (py : LogicalSlotPeer ne (tapeNameBijection tapeMap) (commonGuardSlots ne rosterL) (commonGuardSlots ne rosterR) j y sy) ->
  guardRosterEdge ne (commonGuardSlots ne rosterL) i j = guardRosterEdge ne (commonGuardSlots ne rosterR) (physicalPeer px) (physicalPeer py)
independentRosterPrecedenceAt {name} {key} {world} {error} {value} ne ke protocol left right inputs cap rosterL rosterR redL redR tapeMap
    {i} {j} {x} {y} {sx} {sy} px py = trans (edgeAtSites ne sx sy)
      (trans (cong2 (\h, t => h || t) (rootInfo modeX modeY Refl Refl Refl Refl)
        (cong2 (\h, t => h || t) scopeSame (localInfo modeX modeY Refl Refl Refl Refl))) (sym (edgeAtSites ne (peerSite px) (peerSite py))))
  where
    0 chi : NameBijection name
    chi = tapeNameBijection tapeMap

    0 xR, yR : GuardSlot name key world error value
    xR = peerSlot px
    yR = peerSlot py

    0 ii, jj : Nat
    ii = physicalPeer px
    jj = physicalPeer py

    0 roles : {id : Nat} -> {a : GuardSlot name key world error value} -> {sa : WordSite id (commonGuardSlots ne rosterL) a} ->
      (pair : LogicalSlotPeer ne chi (commonGuardSlots ne rosterL) (commonGuardSlots ne rosterR) id a sa) ->
      MatchedSlotRoles (slotRole a) (slotRole (peerSlot pair))
    roles {a} {sa} pair = roleSameness _ _ (trans
      (roleCodeReadsClass a (nativeRosterShape ne rosterL (siteInWord sa)))
      (trans (sym (roleCodeRenamed chi (classifySlot a))) (trans (cong classRoleCode (peerClass pair))
        (sym (roleCodeReadsClass (peerSlot pair) (nativeRosterShape ne rosterR (siteInWord (peerSite pair))))))))

    0 modeX : MatchedSlotRoles (slotRole x) (slotRole xR)
    modeX = roles px

    0 modeY : MatchedSlotRoles (slotRole y) (slotRole yR)
    modeY = roles py

    0 renamedX : renamedGuardAction chi (slotAction x) = slotAction xR
    renamedX = logicalPeerRenamesLabel ne ke protocol left inputs cap rosterL rosterR tapeMap px

    0 renamedY : renamedGuardAction chi (slotAction y) = slotAction yR
    renamedY = logicalPeerRenamesLabel ne ke protocol left inputs cap rosterL rosterR tapeMap py

    0 scopeSame : birthScope ne (slotAction x) (slotAction y) = birthScope ne (slotAction xR) (slotAction yR)
    scopeSame = trans (scopeUnderMap ne chi (slotAction x) (slotAction y)) (cong2 (birthScope ne) renamedX renamedY)

    0 pairedClassOrder : classifySlot x = classifySlot y -> lt i j = lt ii jj
    pairedClassOrder same = trans (eqClassOrder ne sx sy same) (trans (cong2 lt (peerCopy px) (peerCopy py))
      (sym (eqClassOrder ne (peerSite px) (peerSite py)
        (trans (sym (peerClass px)) (trans (cong (renamedInputClass chi) same) (peerClass py))))))

    0 inactiveHead : (a, b, t, u : Bool) -> (a && False && t) = (b && False && u)
    inactiveHead False False _ _ = Refl
    inactiveHead False True _ _ = Refl
    inactiveHead True False _ _ = Refl
    inactiveHead True True _ _ = Refl

    0 inactiveTail : (a, b : Bool) -> (a && True && False) = (b && True && False)
    inactiveTail False False = Refl
    inactiveTail False True = Refl
    inactiveTail True False = Refl
    inactiveTail True True = Refl

    0 rootInfo : {ax, ay, bx, by : SlotRole name} -> MatchedSlotRoles ax bx -> MatchedSlotRoles ay by ->
      slotRole x = ax -> slotRole y = ay -> slotRole xR = bx -> slotRole yR = by ->
      (lt i j && chainRole RootChain ax && chainRole RootChain ay) = (lt ii jj && chainRole RootChain bx && chainRole RootChain by)
    rootInfo EqualRoots EqualRoots xa ya _ _ = cong (\b => b && True && True)
      (pairedClassOrder (trans (rootRoleClass x xa) (sym (rootRoleClass y ya))))
    rootInfo EqualRoots EqualControl _ _ _ _ = inactiveTail (lt i j) (lt ii jj)
    rootInfo EqualRoots (EqualRegistration _ _ _ _) _ _ _ _ = inactiveTail (lt i j) (lt ii jj)
    rootInfo EqualRoots (EqualActivation _ _) _ _ _ _ = inactiveTail (lt i j) (lt ii jj)
    rootInfo {ay} {by} EqualControl _ _ _ _ _ = inactiveHead (lt i j) (lt ii jj) (chainRole RootChain ay) (chainRole RootChain by)
    rootInfo {ay} {by} (EqualRegistration _ _ _ _) _ _ _ _ _ = inactiveHead (lt i j) (lt ii jj) (chainRole RootChain ay) (chainRole RootChain by)
    rootInfo {ay} {by} (EqualActivation _ _) _ _ _ _ _ = inactiveHead (lt i j) (lt ii jj) (chainRole RootChain ay) (chainRole RootChain by)

    0 xOwnerMapped : renameForward chi (actionOwner (slotAction x)) = actionOwner (slotAction xR)
    xOwnerMapped = trans (sym (renamedActionOwner chi (slotAction x))) (cong actionOwner renamedX)

    0 yOwnerMapped : renameForward chi (actionOwner (slotAction y)) = actionOwner (slotAction yR)
    yOwnerMapped = trans (sym (renamedActionOwner chi (slotAction y))) (cong actionOwner renamedY)

    0 actorSame : sameName ne (actionOwner (slotAction x)) (actionOwner (slotAction y)) =
      sameName ne (actionOwner (slotAction xR)) (actionOwner (slotAction yR))
    actorSame = trans (sameNameUnderMap ne chi (actionOwner (slotAction x)) (actionOwner (slotAction y)))
      (cong2 (sameName ne) xOwnerMapped yOwnerMapped)

    0 activationInfo : (a, b : Nat) -> slotRole x = ActivationSlot a -> slotRole y = ActivationSlot b ->
      (sameName ne (actionOwner (slotAction x)) (actionOwner (slotAction y)) && lt i j) =
      (sameName ne (actionOwner (slotAction xR)) (actionOwner (slotAction yR)) && lt ii jj)
    activationInfo a b xa ya = trans (guarded (sameName ne (actionOwner (slotAction x)) (actionOwner (slotAction y))) Refl)
      (cong (\on => on && lt ii jj) actorSame)
      where
        0 guarded : (on : Bool) -> sameName ne (actionOwner (slotAction x)) (actionOwner (slotAction y)) = on ->
          (on && lt i j) = (on && lt ii jj)
        guarded False _ = Refl
        guarded True yes = pairedClassOrder (trans (activationRoleClass x a xa)
          (trans (cong activationClass (readName ne (actionOwner (slotAction x)) (actionOwner (slotAction y)) yes))
            (sym (activationRoleClass y b ya))))

    0 siblingInfo : (a, b, c, d : name) -> (r, s, t, u : Nat) ->
      slotRole x = RegistrationSlot a r -> slotRole y = RegistrationSlot b s ->
      slotRole xR = RegistrationSlot c t -> slotRole yR = RegistrationSlot d u ->
      (sameName ne a b && lt r s) = (sameName ne c d && lt t u)
    siblingInfo a b c d r s t u rx ry rxR ryR = finish
      (pairedRosterBirths ne ke protocol left right inputs cap rosterL rosterR redL redR tapeMap (siteInWord sx) (siteInWord (peerSite px)) renamedX a c r t rx rxR)
      (pairedRosterBirths ne ke protocol left right inputs cap rosterL rosterR redL redR tapeMap (siteInWord sy) (siteInWord (peerSite py)) renamedY b d s u ry ryR)
      where
        0 finish : MatchedRosterBirths rosterR x xR a c r t -> MatchedRosterBirths rosterR y yR b d s u ->
          (sameName ne a b && lt r s) = (sameName ne c d && lt t u)
        finish first second = trans (sym (cong2 (\h, t => h && t) (cong2 (sameName ne) (leftBirthParent first) (leftBirthParent second))
          (cong2 lt (leftBirthSite first) (leftBirthSite second))))
          (trans (pairedSiblingGuardPrecedence ne ke protocol left right inputs (retainedBirthChronologies (orchestrationSlots rosterR))
            (MkCanonicalizationPremises (nativeLeftReplay cap)) (MkCanonicalizationPremises (nativeRightReplay cap))
            (nativeLeftUnique cap) (nativeRightUnique cap) redL redR
            (leftBirthCell first) (leftBirthCell second) (rightBirthCell first) (rightBirthCell second)
            (leftBirthMember first) (leftBirthMember second) (rightBirthMember first) (rightBirthMember second)
            (birthCellMatch first) (birthCellMatch second))
            (cong2 (\h, t => h && t) (cong2 (sameName ne) (rightBirthParent first) (rightBirthParent second))
              (cong2 lt (rightBirthSite first) (rightBirthSite second))))

    0 localInfo : {ax, ay, bx, by : SlotRole name} -> MatchedSlotRoles ax bx -> MatchedSlotRoles ay by ->
      slotRole x = ax -> slotRole y = ay -> slotRole xR = bx -> slotRole yR = by ->
      slotLocalPrecedence ne i j x y ax ay = slotLocalPrecedence ne ii jj xR yR bx by
    localInfo EqualRoots _ _ _ _ _ = Refl
    localInfo EqualControl _ _ _ _ _ = Refl
    localInfo (EqualRegistration _ _ _ _) EqualRoots _ _ _ _ = Refl
    localInfo (EqualRegistration _ _ _ _) EqualControl _ _ _ _ = Refl
    localInfo (EqualRegistration _ _ _ _) (EqualActivation _ _) _ _ _ _ = Refl
    localInfo (EqualRegistration a c r t) (EqualRegistration b d s u) rx ry rxR ryR = siblingInfo a b c d r s t u rx ry rxR ryR
    localInfo (EqualActivation _ _) EqualRoots _ _ _ _ = Refl
    localInfo (EqualActivation _ _) EqualControl _ _ _ _ = Refl
    localInfo (EqualActivation _ _) (EqualRegistration _ _ _ _) _ _ _ _ = Refl
    localInfo (EqualActivation a _) (EqualActivation b _) rx ry _ _ = activationInfo a b rx ry
