module DGamma.L2R25OrderedAdapter

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6ForcedScan
import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireSpine
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23ChainWord
import DGamma.L2R25StableSchedule
import DGamma.L2R25StableMotion
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Source-only alphabet certificate for an old OrderedGroupTail. Combine
||| it with that spine's actual checked steps and real child lookups.
public export
data StableAlphabet : {name, key, world, error : Type} -> {value : key -> Type} ->
  (owner : name) -> (name -> Type) -> Action name key value world error -> Type where
  AllowedWait : {name, key, world, error : Type} -> {value : key -> Type} ->
    {owner : name} -> {eligible : name -> Type} -> {child : name} ->
    (0 allowed : eligible child) -> StableAlphabet {key} {world} {error} {value} owner eligible (ORetire child)
  AllowedBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
    {owner, root : name} -> {eligible : name -> Type} -> {component : Component key value world error} ->
    (0 foreign : Not (owner = root)) -> (0 separate : (child : name) -> eligible child -> Not (child = root)) ->
    StableAlphabet owner eligible (OInsert root Root component)

0 splitAlphabet : {item : Type} -> {p : item -> Type} -> (left, right : List item) ->
  All p (left ++ right) -> (All p left, All p right)
splitAlphabet [] right allItems = ([], allItems)
splitAlphabet (_ :: rest) right (first :: later) = case splitAlphabet rest right later of
  (before, afterRun) => (first :: before, afterRun)

||| Reuse the actual R22 Retire spine, including lookup and state indices;
||| the new class contributes only eligibility of the physically named child.
export
0 prependEligibleSpine : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner, root : name} -> {eligible : name -> Type} -> {d, n : Nat} ->
  {initial, boundary, first, mid, last : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {preSegment : Transitions first mid} -> {rest : Transitions mid last} ->
  RetireSpine ne ke root owner d preSegment -> (0 allowed : All (StableAlphabet owner eligible) (chainWord preSegment)) ->
  StableSchedule ne ke owner eligible base n rest -> StableSchedule ne ke owner eligible base n (appendTransitions preSegment rest)
prependEligibleSpine (RetireEmpty state) allowed tail = tail
prependEligibleSpine {ne} {ke} {owner} {eligible} {base} {root} {n} {rest}
  (RetireSnoc {pre} earlier latest) allowed tail =
  case splitAlphabet (chainWord pre) [ORetire (retiredChild latest)]
    (replace {p = All (StableAlphabet owner eligible)} (chainWordAppend pre (MoreTransitions (foreignRetireEdge latest) NoTransitions)) allowed) of
    (before, AllowedWait member :: []) => replace {p = StableSchedule ne ke owner eligible base n}
      (sym (appendTransitionsAssociative pre (MoreTransitions (foreignRetireEdge latest) NoTransitions) rest))
      (prependEligibleSpine earlier before (StableWait (stabilizeForeign latest member) tail))

||| Embed the old arbitrary ordered group when the source's whole label
||| alphabet obeys one immutable eligibility class. Returned trace index is
||| EXACTLY the native input, even for independently sized delay spines.
export
0 stableFromOrderedGroup : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
  {initial, boundary, first, last : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {trace : Transitions first last} -> OrderedGroupTail ne ke owner base trace ->
  (0 allowed : All (StableAlphabet owner eligible) (chainWord trace)) ->
  (n : Nat ** StableSchedule ne ke owner eligible base n trace)
stableFromOrderedGroup (OrderedTailDone state) allowed = (0 ** StableEnd state)
stableFromOrderedGroup {ne} {ke} {owner} {eligible} (OrderedTailBirth {cut} {born} {prefixRun} {rest} root comp delay checked noRelease more) allowed =
  case splitAlphabet (chainWord prefixRun) (OInsert root Root comp :: chainWord rest)
    (replace {p = All (StableAlphabet owner eligible)}
      (chainWordAppend prefixRun (MoreTransitions (Fired {before = cut} {afterState = born} ne ke (OInsert root Root comp) OInsertTag checked) rest)) allowed) of
    (before, AllowedBirth foreign separate :: afterBirth) => case stableFromOrderedGroup more afterBirth of
      (n ** tail) => (S n ** prependEligibleSpine delay before (StableBirth {first = cut} {mid = born} root comp checked noRelease foreign separate tail))
