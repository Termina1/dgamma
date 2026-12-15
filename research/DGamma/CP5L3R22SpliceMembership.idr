module DGamma.CP5L3R22SpliceMembership

import Data.List
import Data.List.Elem

%default total
%unbound_implicits off

||| Membership at the exact pending splice selected by the native match.
||| We never look up the event by a decidable equality or assert that equal
||| event values can only occur once.
public export
0 l3r22SpliceMembership :
  {element : Type} -> (before : List element) -> (matched : element) -> (afterList : List element) ->
  ( Elem matched (before ++ (matched :: afterList)),
    (selected : element) -> Elem selected (before ++ (matched :: afterList)) ->
      Either (selected = matched) (Elem selected (before ++ afterList)),
    (selected : element) -> Elem selected (before ++ afterList) -> Elem selected (before ++ (matched :: afterList)) )
l3r22SpliceMembership {element} [] matched afterList = (Here, classify, lift)
  where
    0 classify : (selected : element) -> Elem selected (matched :: afterList) ->
      Either (selected = matched) (Elem selected afterList)
    classify _ Here = Left Refl
    classify _ (There old) = Right old
    0 lift : (selected : element) -> Elem selected afterList -> Elem selected (matched :: afterList)
    lift _ old = There old
l3r22SpliceMembership {element} (headEntry :: before) matched afterList =
  case l3r22SpliceMembership before matched afterList of
    (atSplice, classify, lift) =>
      (There atSplice, beforeCase classify, beforeLift lift)
  where
    0 beforeCase :
      ((selected : element) -> Elem selected (before ++ (matched :: afterList)) ->
        Either (selected = matched) (Elem selected (before ++ afterList))) ->
      (selected : element) -> Elem selected (headEntry :: (before ++ (matched :: afterList))) ->
      Either (selected = matched) (Elem selected (headEntry :: (before ++ afterList)))
    beforeCase _ _ Here = Right Here
    beforeCase classify selected (There later) = case classify selected later of
      Left equal => Left equal
      Right previous => Right (There previous)
    0 beforeLift :
      ((selected : element) -> Elem selected (before ++ afterList) -> Elem selected (before ++ (matched :: afterList))) ->
      (selected : element) -> Elem selected (headEntry :: (before ++ afterList)) ->
      Elem selected (headEntry :: (before ++ (matched :: afterList)))
    beforeLift _ _ Here = Here
    beforeLift lift selected (There later) = There (lift selected later)
