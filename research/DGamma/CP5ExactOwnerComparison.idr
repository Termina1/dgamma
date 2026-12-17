module DGamma.CP5ExactOwnerComparison

import DGamma.CP3
import DGamma.CP5ExactGuardLegal
import DGamma.CP5ExactOwnerWords
import DGamma.Effects
import Data.List
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

public export
selectExactOwner : {name, gamma : Type} -> {0 stage : name -> Type} ->
  DecEq name -> name -> List (ExactLetter name gamma stage) -> List (ExactLetter name gamma stage)
selectExactOwner ne actor = filter (\letter => isYes (decEq @{ne} (letterOwner letter) actor))

public export
dropExactOwner : {name, gamma : Type} -> {0 stage : name -> Type} ->
  DecEq name -> name -> List (ExactLetter name gamma stage) -> List (ExactLetter name gamma stage)
dropExactOwner ne actor = filter (\letter => not (isYes (decEq @{ne} (letterOwner letter) actor)))

export
0 exactStablePartition : {name, gamma : Type} -> {stage : name -> Type} ->
  (ne : DecEq name) -> (actor : name) -> (word : List (ExactLetter name gamma stage)) ->
  ExactOwnerPartition actor word (selectExactOwner ne actor word) (dropExactOwner ne actor word)
exactStablePartition ne actor [] = ExactPartitionNil
exactStablePartition ne actor (head :: rest) with (decEq @{ne} (letterOwner head) actor)
  exactStablePartition ne actor (head :: rest) | Yes eq = ExactPartitionOwn eq (exactStablePartition ne actor rest)
  exactStablePartition ne actor (head :: rest) | No apart = ExactPartitionOther apart (exactStablePartition ne actor rest)

0 dropExactBound : {name, gamma : Type} -> {stage : name -> Type} ->
  (ne : DecEq name) -> (actor : name) -> (word : List (ExactLetter name gamma stage)) ->
  LTE (length (dropExactOwner ne actor word)) (length word)
dropExactBound ne actor [] = LTEZero
dropExactBound ne actor (head :: rest) with (decEq @{ne} (letterOwner head) actor)
  dropExactBound ne actor (_ :: rest) | Yes eq = lteSuccRight (dropExactBound ne actor rest)
  dropExactBound ne actor (_ :: rest) | No apart = LTESucc (dropExactBound ne actor rest)

0 dropExactHeadBound : {name, gamma : Type} -> {stage : name -> Type} ->
  (ne : DecEq name) -> (head : ExactLetter name gamma stage) -> (rest : List (ExactLetter name gamma stage)) ->
  LTE (length (dropExactOwner ne (letterOwner head) (head :: rest))) (length rest)
dropExactHeadBound ne head rest with (decEq @{ne} (letterOwner head) (letterOwner head))
  dropExactHeadBound ne head rest | Yes _ = dropExactBound ne (letterOwner head) rest
  dropExactHeadBound _ _ _ | No apart = void (apart Refl)

0 selectExactHeadPositive : {name, gamma : Type} -> {stage : name -> Type} ->
  (ne : DecEq name) -> (head : ExactLetter name gamma stage) -> (rest : List (ExactLetter name gamma stage)) ->
  Not (length (selectExactOwner ne (letterOwner head) (head :: rest)) = 0)
selectExactHeadPositive ne head rest with (decEq @{ne} (letterOwner head) (letterOwner head))
  selectExactHeadPositive ne head rest | Yes _ = SIsNotZ
  selectExactHeadPositive _ _ _ | No apart = void (apart Refl)

0 selectExactNo : {name, gamma : Type} -> {stage : name -> Type} ->
  (ne : DecEq name) -> (head : ExactLetter name gamma stage) -> (actor : name) ->
  Not (letterOwner head = actor) -> (tail : List (ExactLetter name gamma stage)) ->
  selectExactOwner ne actor (head :: tail) = selectExactOwner ne actor tail
selectExactNo ne head actor deny tail with (decEq @{ne} (letterOwner head) actor)
  selectExactNo _ _ _ deny _ | Yes eq = void (deny eq)
  selectExactNo _ _ _ _ _ | No _ = Refl

0 selectDroppedSame : {name, gamma : Type} -> {stage : name -> Type} ->
  (ne : DecEq name) -> (actor : name) -> (word : List (ExactLetter name gamma stage)) ->
  selectExactOwner ne actor (dropExactOwner ne actor word) = []
selectDroppedSame ne actor [] = Refl
selectDroppedSame ne actor (head :: rest) with (decEq @{ne} (letterOwner head) actor)
  selectDroppedSame ne actor (head :: rest) | Yes _ = selectDroppedSame ne actor rest
  selectDroppedSame ne actor (head :: rest) | No apart =
    trans (selectExactNo ne head actor apart (dropExactOwner ne actor rest)) (selectDroppedSame ne actor rest)

0 selectDroppedOther : {name, gamma : Type} -> {stage : name -> Type} ->
  (ne : DecEq name) -> (watching, erased : name) -> Not (watching = erased) ->
  (word : List (ExactLetter name gamma stage)) -> selectExactOwner ne watching (dropExactOwner ne erased word) = selectExactOwner ne watching word
selectDroppedOther ne watching erased apart [] = Refl
selectDroppedOther ne watching erased apart (head :: tail) with (decEq @{ne} (letterOwner head) erased)
  selectDroppedOther ne watching erased apart (head :: tail) | Yes erasedHead with (decEq @{ne} (letterOwner head) watching)
    selectDroppedOther ne watching erased apart (head :: tail) | Yes erasedHead | Yes watchingHead =
      void (apart (trans (sym watchingHead) erasedHead))
    selectDroppedOther ne watching erased apart (head :: tail) | Yes erasedHead | No _ = selectDroppedOther ne watching erased apart tail
  selectDroppedOther ne watching erased apart (head :: tail) | No otherHead with (decEq @{ne} (letterOwner head) watching)
    selectDroppedOther ne watching erased apart (head :: tail) | No otherHead | Yes _ =
      cong (head ::) (selectDroppedOther ne watching erased apart tail)
    selectDroppedOther ne watching erased apart (head :: tail) | No otherHead | No _ = selectDroppedOther ne watching erased apart tail

||| Equality of each selected *program action*, not equality at a reached
||| state. The lengths distinguish an empty program from an idle generator.
public export
ExactOwnerAgreementAt : {name, gamma : Type} -> {sl, sr : name -> Type} ->
  DecEq name -> NameBijection name ->
  ((actor : name) -> sl actor -> EffFn gamma) -> ((actor : name) -> sr actor -> EffFn gamma) ->
  List (ExactLetter name gamma sl) -> List (ExactLetter name gamma sr) -> name -> Type
ExactOwnerAgreementAt ne rho el er left right actor =
  (length (selectExactOwner ne actor left) = length (selectExactOwner ne (renameForward rho actor) right),
   (s : gamma) -> runExactLetters el (selectExactOwner ne actor left) s =
     runExactLetters er (selectExactOwner ne (renameForward rho actor) right) s)

public export
ExactOwnerAgreement : {name, gamma : Type} -> {sl, sr : name -> Type} ->
  DecEq name -> NameBijection name ->
  ((actor : name) -> sl actor -> EffFn gamma) -> ((actor : name) -> sr actor -> EffFn gamma) ->
  List (ExactLetter name gamma sl) -> List (ExactLetter name gamma sr) -> Type
ExactOwnerAgreement ne rho el er left right =
  (actor : name) -> ExactOwnerAgreementAt ne rho el er left right actor

0 dropExactAgreement : {name, gamma : Type} -> {sl, sr : name -> Type} ->
  (ne : DecEq name) -> (rho : NameBijection name) ->
  {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  (owner : name) -> (left : List (ExactLetter name gamma sl)) -> (right : List (ExactLetter name gamma sr)) ->
  ExactOwnerAgreement ne rho el er left right ->
  ExactOwnerAgreement ne rho el er (dropExactOwner ne owner left) (dropExactOwner ne (renameForward rho owner) right)
dropExactAgreement {el} {er} ne rho owner left right agrees watched with (decEq @{ne} watched owner)
  dropExactAgreement {el} {er} ne rho owner left right agrees owner | Yes Refl =
    let 0 emptL = selectDroppedSame ne owner left
        0 emptR = selectDroppedSame ne (renameForward rho owner) right in
      (trans (cong length emptL) (sym (cong length emptR)),
       \s => trans (cong (\w => runExactLetters el w s) emptL) (sym (cong (\w => runExactLetters er w s) emptR)))
  dropExactAgreement {el} {er} ne rho owner left right agrees watched | No apart =
    let 0 keepsL = selectDroppedOther ne watched owner apart left
        0 keepsR = selectDroppedOther ne (renameForward rho watched) (renameForward rho owner)
          (\eq => apart (trans (sym (renameLeftInverse rho watched)) (trans (cong (renameBackward rho) eq) (renameLeftInverse rho owner)))) right in
      (trans (cong length keepsL) (trans (fst (agrees watched)) (sym (cong length keepsR))),
       \s => trans (cong (\w => runExactLetters el w s) keepsL)
         (trans (snd (agrees watched) s) (sym (cong (\w => runExactLetters er w s) keepsR))))

0 emptyLImpliesEmptyR : {name, gamma : Type} -> {sl, sr : name -> Type} ->
  (ne : DecEq name) -> (rho : NameBijection name) ->
  {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  (right : List (ExactLetter name gamma sr)) -> ExactOwnerAgreement ne rho el er [] right -> right = []
emptyLImpliesEmptyR ne rho [] agrees = Refl
emptyLImpliesEmptyR ne rho (head :: rest) agrees = void (selectExactHeadPositive ne head rest
  (trans (sym (cong (\actor => length (selectExactOwner ne actor (head :: rest))) (renameRightInverse rho (letterOwner head))))
    (sym (fst (agrees (renameBackward rho (letterOwner head)))))))

||| Compare exact effects on Γ without moving a native step. Peel the
||| same owner from both actual residual words and commute its program
||| last, until both words are exhausted. Renaming only selects the peer;
||| it does not change order or assert equality of the native tapes.
export
0 exactCompareOwnerWords : {name, gamma : Type} -> {sl, sr : name -> Type} ->
  (ne : DecEq name) -> (rho : NameBijection name) ->
  {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  ExactIteratorPairwise name gamma sl el -> ExactIteratorPairwise name gamma sr er ->
  (left : List (ExactLetter name gamma sl)) -> (right : List (ExactLetter name gamma sr)) ->
  {0 s : gamma} -> WitnessedLetters el left s -> WitnessedLetters er right s ->
  ExactOwnerAgreement ne rho el er left right -> runExactLetters el left s = runExactLetters er right s
exactCompareOwnerWords {name} {gamma} {sl} {sr} ne rho {el} {er} lawsL lawsR left right pathL pathR agrees =
  compare (length left) left right pathL pathR agrees reflexive
  where
    0 compare : (fuel : Nat) -> (left : List (ExactLetter name gamma sl)) -> (right : List (ExactLetter name gamma sr)) ->
      {0 s : gamma} -> WitnessedLetters el left s -> WitnessedLetters er right s -> ExactOwnerAgreement ne rho el er left right ->
      LTE (length left) fuel -> runExactLetters el left s = runExactLetters er right s
    compare _ [] right _ _ agrees _ = case emptyLImpliesEmptyR ne rho {el} {er} right agrees of
      Refl => Refl
    compare Z (_ :: _) _ _ _ _ LTEZero impossible
    compare (S fuel) (head :: tail) right {s} pathL pathR agrees (LTESucc bound) =
      case exactGroupOwnerLast el lawsL (exactStablePartition ne (letterOwner head) (head :: tail)) pathL of
        (groupedL, regroupsL) => case exactGroupOwnerLast er lawsR
          (exactStablePartition ne (renameForward rho (letterOwner head)) right) pathR of
          (groupedR, regroupsR) => case exactSplitWitnessed el (dropExactOwner ne (letterOwner head) (head :: tail)) groupedL of
            (earlierL, _) => case exactSplitWitnessed er (dropExactOwner ne (renameForward rho (letterOwner head)) right) groupedR of
              (earlierR, _) =>
                let 0 dropSame = compare fuel (dropExactOwner ne (letterOwner head) (head :: tail))
                      (dropExactOwner ne (renameForward rho (letterOwner head)) right) earlierL earlierR
                      (dropExactAgreement ne rho (letterOwner head) (head :: tail) right agrees)
                      (transitive (dropExactHeadBound ne head tail) bound) in
                  trans regroupsL
                    (trans (exactLettersAppend el (dropExactOwner ne (letterOwner head) (head :: tail)) (selectExactOwner ne (letterOwner head) (head :: tail)) s)
                      (trans (snd (agrees (letterOwner head)) (runExactLetters el (dropExactOwner ne (letterOwner head) (head :: tail)) s))
                        (trans (cong (runExactLetters er (selectExactOwner ne (renameForward rho (letterOwner head)) right)) dropSame)
                          (trans (sym (exactLettersAppend er (dropExactOwner ne (renameForward rho (letterOwner head)) right)
                            (selectExactOwner ne (renameForward rho (letterOwner head)) right) s)) (sym regroupsR)))))
