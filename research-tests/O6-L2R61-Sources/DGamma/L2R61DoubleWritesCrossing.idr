module DGamma.L2R61DoubleWritesCrossing

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.L2R60NativeReplaceCrossing

%default total
%unbound_implicits off

||| Move one pair of ordered physical row writes across a distinct pair.
||| Only distinct-key crossings are used. No local edit is contracted.
export
0 doubleWritesCrossing : {name : Type} -> {row : name -> Type} ->
  (ne : DecEq name) -> (left, right : name) -> (0 apart : Not (left = right)) ->
  (leftOpen, leftDone : row left) -> (rightOpen, rightDone : row right) ->
  (entries : List (Binding name row)) ->
  replaceEntries {key = name} {value = row} @{ne} left leftDone (replaceEntries {key = name} {value = row} @{ne} left leftOpen
    (replaceEntries {key = name} {value = row} @{ne} right rightDone (replaceEntries {key = name} {value = row} @{ne} right rightOpen entries))) =
  replaceEntries {key = name} {value = row} @{ne} right rightDone (replaceEntries {key = name} {value = row} @{ne} right rightOpen
    (replaceEntries {key = name} {value = row} @{ne} left leftDone (replaceEntries {key = name} {value = row} @{ne} left leftOpen entries)))
doubleWritesCrossing ne left right apart leftOpen leftDone rightOpen rightDone entries =
  trans (cong (replaceEntries {key = name} {value = row} @{ne} left leftDone)
    (nativeReplaceCrossing ne left right apart leftOpen rightDone (replaceEntries {key = name} {value = row} @{ne} right rightOpen entries)))
  (trans (nativeReplaceCrossing ne left right apart leftDone rightDone
    (replaceEntries {key = name} {value = row} @{ne} left leftOpen (replaceEntries {key = name} {value = row} @{ne} right rightOpen entries)))
  (trans (cong (\rows => replaceEntries {key = name} {value = row} @{ne} right rightDone (replaceEntries {key = name} {value = row} @{ne} left leftDone rows))
    (nativeReplaceCrossing ne left right apart leftOpen rightOpen entries))
  (cong (replaceEntries {key = name} {value = row} @{ne} right rightDone)
    (nativeReplaceCrossing ne left right apart leftDone rightOpen (replaceEntries {key = name} {value = row} @{ne} left leftOpen entries)))))
