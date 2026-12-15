module DGamma.R253WordRunStep

import DGamma.R253WordChoiceMember
import DGamma.R253WordChoices
import DGamma.R253WordCrossing
import DGamma.R253WordRuns
import Data.List
import Data.List.Elem

%default total
%unbound_implicits off

||| Prefix a certified label step to membership in the remaining search.
public export
0 r253WordRunStep :
  {item : Type} -> {leftOK, rightOK : item -> Bool} -> {before, middle, after : List item} ->
  (count : Nat) -> R253WordCrossing leftOK rightOK before middle ->
  Elem after (r253WordRuns leftOK rightOK count middle) ->
  Elem after (r253WordRuns leftOK rightOK (S count) before)
r253WordRunStep {item} {leftOK} {rightOK} {before} {middle} {after} count head rest =
  choose (r253WordChoices leftOK rightOK before) [] (r253WordChoiceMember head)
  where
    0 appendLeft : {leading, suffix : List (List item)} -> Elem after leading -> Elem after (leading ++ suffix)
    appendLeft Here = Here
    appendLeft (There member) = There (appendLeft member)

    0 appendRight : (leading : List (List item)) -> {suffix : List (List item)} ->
      Elem after suffix -> Elem after (leading ++ suffix)
    appendRight [] member = member
    appendRight (_ :: tail) member = There (appendRight tail member)

    0 keep : (options, leading : List (List item)) -> Elem after leading ->
      Elem after (foldl (\seen, next => seen ++ r253WordRuns leftOK rightOK count next) leading options)
    keep [] leading member = member
    keep (one :: tail) leading member =
      keep tail (leading ++ r253WordRuns leftOK rightOK count one) (appendLeft member)

    0 choose : (options, leading : List (List item)) -> Elem middle options ->
      Elem after (foldl (\seen, next => seen ++ r253WordRuns leftOK rightOK count next) leading options)
    choose (_ :: tail) leading Here = keep tail (leading ++ r253WordRuns leftOK rightOK count middle) (appendRight leading rest)
    choose (one :: tail) leading (There later) = choose tail (leading ++ r253WordRuns leftOK rightOK count one) later
