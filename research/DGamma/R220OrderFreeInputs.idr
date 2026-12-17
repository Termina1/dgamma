module DGamma.R220OrderFreeInputs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13ControlHead
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213ProvisionSource
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220PairControlRows
import DGamma.Section3Example
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

public export
PairState : Type
PairState = SystemState Nat ToyKey ToyValue ToyRuntime String

public export
PairAction : Type
PairAction = Action Nat ToyKey ToyValue ToyRuntime String

public export
pairNames : DecEq Nat
pairNames = %search

public export
pairKeys : DecEq ToyKey
pairKeys = %search

public export
0 pairAB : Transitions (r213PairCut 0) (r213PairCut 18)
pairAB = licensedTrace r213PairPlan

public export
0 pairBA : Transitions (r213PairCut 0) (fst r220BAPlan)
pairBA = licensedTrace (snd r220BAPlan)

public export
swapBirthSlot : Nat -> Nat
swapBirthSlot 3 = 11
swapBirthSlot 11 = 3
swapBirthSlot site = site

0 swapBirthInvolutive : (site : Nat) -> swapBirthSlot (swapBirthSlot site) = site
swapBirthInvolutive 0 = Refl
swapBirthInvolutive 1 = Refl
swapBirthInvolutive 2 = Refl
swapBirthInvolutive 3 = Refl
swapBirthInvolutive 4 = Refl
swapBirthInvolutive 5 = Refl
swapBirthInvolutive 6 = Refl
swapBirthInvolutive 7 = Refl
swapBirthInvolutive 8 = Refl
swapBirthInvolutive 9 = Refl
swapBirthInvolutive 10 = Refl
swapBirthInvolutive 11 = Refl
swapBirthInvolutive (S (S (S (S (S (S (S (S (S (S (S (S _)))))))))))) = Refl

||| This is the map for the theorem's literal external inputs, not the
||| macro replay's name swap. All four historical roots remain fixed.
public export
pairGenerations : RegistrationGenerationBijection Nat
pairGenerations = MkRegistrationGenerationBijection move move inverse inverse
  where
    move : RegistrationGeneration Nat -> RegistrationGeneration Nat
    move (MkRegistrationGeneration actor site) = MkRegistrationGeneration actor (swapBirthSlot site)

    0 inverse : (stamp : RegistrationGeneration Nat) -> move (move stamp) = stamp
    inverse (MkRegistrationGeneration actor site) = cong (MkRegistrationGeneration actor) (swapBirthInvolutive site)

0 rowsAB : List (ControlRow Nat)
rowsAB = [(4, False, MkRegistrationGeneration 5 3), (6, True, MkRegistrationGeneration 5 3),
          (12, False, MkRegistrationGeneration 1 11), (14, True, MkRegistrationGeneration 1 11)]

0 rowsBA : List (ControlRow Nat)
rowsBA = [(4, False, MkRegistrationGeneration 1 3), (6, True, MkRegistrationGeneration 1 3),
          (12, False, MkRegistrationGeneration 5 11), (14, True, MkRegistrationGeneration 5 11)]

data ObservedRoster : {0 first, end : PairState} ->
  Nat -> GenerationEnvironment Nat -> Transitions first end -> List (ControlRow Nat) -> Type where
  RosterEnd : {0 s : PairState} -> {0 site : Nat} -> {0 live : GenerationEnvironment Nat} ->
    ObservedRoster site live (the (Transitions s s) NoTransitions) []
  RosterSkip : {0 first, mid, end : PairState} ->
    {0 edge : Transition first mid} -> {0 rest : Transitions mid end} ->
    {0 site : Nat} -> {0 live : GenerationEnvironment Nat} -> {0 rows : List (ControlRow Nat)} ->
    l3r13ControlHead pairNames site live first (transitionAction edge) = [] ->
    ObservedRoster (S site) (advanceGenerationEnvironment @{pairNames} site (transitionAction edge) live) rest rows ->
    ObservedRoster site live (MoreTransitions edge rest) rows
  RosterOne : {0 first, mid, end : PairState} ->
    {0 edge : Transition first mid} -> {0 rest : Transitions mid end} ->
    {0 site : Nat} -> {0 live : GenerationEnvironment Nat} -> {0 row : ControlRow Nat} -> {0 rows : List (ControlRow Nat)} ->
    l3r13ControlHead pairNames site live first (transitionAction edge) = [row] ->
    ObservedRoster (S site) (advanceGenerationEnvironment @{pairNames} site (transitionAction edge) live) rest rows ->
    ObservedRoster site live (MoreTransitions edge rest) (row :: rows)

0 observeRoster : {0 first, end : PairState} -> {0 tape : Transitions first end} ->
  {0 site : Nat} -> {0 live : GenerationEnvironment Nat} -> {0 rows : List (ControlRow Nat)} ->
  ObservedRoster site live tape rows -> l3r13ControlRoster pairNames site live tape = rows
observeRoster RosterEnd = Refl
observeRoster (RosterSkip {site} {live} {edge} {rest} empty tail) =
  trans (cong (\head => head ++ l3r13ControlRoster pairNames (S site)
    (advanceGenerationEnvironment @{pairNames} site (transitionAction edge) live) rest) empty) (observeRoster tail)
observeRoster (RosterOne {site} {live} {edge} {rest} {row} single tail) =
  trans (cong (\head => head ++ l3r13ControlRoster pairNames (S site)
    (advanceGenerationEnvironment @{pairNames} site (transitionAction edge) live) rest) single) (cong (row ::) (observeRoster tail))

0 observedAB : l3r13ControlRoster pairNames 0 [] pairAB = rowsAB
observedAB = Refl

0 observedBA : l3r13ControlRoster pairNames 0 [] pairBA = rowsBA
observedBA = observeRoster {tape = pairBA} {site = 0} {live = []} $
  RosterSkip Refl $ RosterSkip Refl $ RosterSkip Refl $ RosterSkip Refl $
  RosterOne Refl $ RosterSkip Refl $ RosterOne Refl $
  RosterSkip Refl $ RosterSkip Refl $ RosterSkip Refl $ RosterSkip Refl $ RosterSkip Refl $
  RosterOne Refl $ RosterSkip Refl $ RosterOne Refl $
  RosterSkip Refl $ RosterSkip Refl $ RosterSkip Refl RosterEnd
0 rotateFour : {0 a : Type} -> {0 row, first, second, third, fourth : a} ->
  Elem row [first, second, third, fourth] -> Elem row [third, fourth, first, second]
rotateFour Here = There (There Here)
rotateFour (There Here) = There (There (There Here))
rotateFour (There (There Here)) = Here
rotateFour (There (There (There Here))) = There Here
rotateFour (There (There (There (There absent)))) = absurd absent

0 rotateBlocks : {0 a : Type} -> List a -> List a
rotateBlocks (a :: b :: c :: d :: rest) = c :: d :: a :: b :: rest
rotateBlocks shorter = shorter

0 forwardImage : map (mapControlRow (renameForward r220PositionSwap) (generationForward pairGenerations)) rowsAB =
  rotateBlocks rowsBA
forwardImage = Refl

0 backwardImage : map (mapControlRow (renameBackward r220PositionSwap) (generationBackward pairGenerations)) rowsBA =
  rotateBlocks rowsAB
backwardImage = Refl

0 forwardRows : (row : ControlRow Nat) -> Elem row rowsAB ->
  Elem (mapControlRow (renameForward r220PositionSwap) (generationForward pairGenerations) row) rowsBA
forwardRows row member = rotateFour (replace
  {p = Elem (mapControlRow (renameForward r220PositionSwap) (generationForward pairGenerations) row)}
  forwardImage (elemMap (mapControlRow (renameForward r220PositionSwap) (generationForward pairGenerations)) member))

0 backwardRows : (row : ControlRow Nat) -> Elem row rowsBA ->
  Elem (mapControlRow (renameBackward r220PositionSwap) (generationBackward pairGenerations) row) rowsAB
backwardRows row member = rotateFour (replace
  {p = Elem (mapControlRow (renameBackward r220PositionSwap) (generationBackward pairGenerations) row)}
  backwardImage (elemMap (mapControlRow (renameBackward r220PositionSwap) (generationBackward pairGenerations)) member))

0 pairObservedControls : {0 l0, le, re : PairState} ->
  (0 left : Transitions l0 le) -> (0 right : Transitions l0 re) ->
  {0 leftRows, rightRows : List (ControlRow Nat)} ->
  (0 readLeft : l3r13ControlRoster pairNames 0 [] left = leftRows) ->
  (0 readRight : l3r13ControlRoster pairNames 0 [] right = rightRows) ->
  ((row : ControlRow Nat) -> Elem row leftRows ->
    Elem (mapControlRow (renameForward r220PositionSwap) (generationForward pairGenerations) row) rightRows) ->
  ((row : ControlRow Nat) -> Elem row rightRows ->
    Elem (mapControlRow (renameBackward r220PositionSwap) (generationBackward pairGenerations) row) leftRows) ->
  GeneratedOrchestrationPaired Nat ToyKey ToyRuntime String ToyValue pairNames left right pairGenerations
pairObservedControls left right readLeft readRight forward backward =
  pairControlRows pairNames left right pairGenerations r220PositionSwap
    (\row, member => replace {p = Elem (mapControlRow (renameForward r220PositionSwap)
      (generationForward pairGenerations) row)} (sym readRight)
        (forward row (replace {p = Elem row} readLeft member)))
    (\row, member => replace {p = Elem (mapControlRow (renameBackward r220PositionSwap)
      (generationBackward pairGenerations) row)} (sym readLeft)
        (backward row (replace {p = Elem row} readRight member)))

||| Each generated retirement and removal is matched with its real peer
||| under the transposed block layout. Kind, current generation, and both
||| ordinal inverse laws are certified, with no global order assumption.
export
0 pairControls : GeneratedOrchestrationPaired Nat ToyKey ToyRuntime String ToyValue pairNames pairAB pairBA pairGenerations
pairControls = pairObservedControls pairAB pairBA {leftRows = rowsAB} {rightRows = rowsBA}
  observedAB observedBA forwardRows backwardRows
