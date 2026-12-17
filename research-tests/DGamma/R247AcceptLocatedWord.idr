module DGamma.R247AcceptLocatedWord

import DGamma.R247AcceptLifecycleRun
import Data.List
import Data.List.Quantifiers

%default total
%unbound_implicits off

||| The lexical footprint of a located block: exterior cells cannot be
||| selected lifecycle and interior cells cannot be foreign lifecycle.
public export
0 r247AcceptLocatedWord :
  (front, body, tail : List (Maybe Bool)) ->
  All (\mark => Not (mark = Just True)) front ->
  All (\mark => Not (mark = Just False)) body ->
  All (\mark => Not (mark = Just True)) tail ->
  r247AcceptLifecycleRun False False (front ++ (body ++ tail)) = True
r247AcceptLocatedWord front body tail before inside after = start front before
  where
    0 finish : (seen, closed : Bool) -> (word : List (Maybe Bool)) ->
      All (\mark => Not (mark = Just True)) word -> r247AcceptLifecycleRun seen closed word = True
    finish seen closed [] [] = Refl
    finish seen closed (Nothing :: rest) (_ :: valid) = finish seen closed rest valid
    finish seen closed (Just True :: rest) (notOwn :: valid) = void (notOwn Refl)
    finish seen closed (Just False :: rest) (_ :: valid) = case seen of
      False => finish False closed rest valid
      True => finish True True rest valid

    0 middle : (seen : Bool) -> (word : List (Maybe Bool)) ->
      All (\mark => Not (mark = Just False)) word -> r247AcceptLifecycleRun seen False (word ++ tail) = True
    middle seen [] [] = finish seen False tail after
    middle seen (Nothing :: rest) (_ :: valid) = middle seen rest valid
    middle seen (Just False :: rest) (notForeign :: valid) = void (notForeign Refl)
    middle seen (Just True :: rest) (_ :: valid) = middle True rest valid

    0 start : (word : List (Maybe Bool)) ->
      All (\mark => Not (mark = Just True)) word -> r247AcceptLifecycleRun False False (word ++ (body ++ tail)) = True
    start [] [] = middle False body inside
    start (Nothing :: rest) (_ :: valid) = start rest valid
    start (Just True :: rest) (notOwn :: valid) = void (notOwn Refl)
    start (Just False :: rest) (_ :: valid) = start rest valid
