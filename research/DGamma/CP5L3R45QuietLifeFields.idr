module DGamma.CP5L3R45QuietLifeFields

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.Maybe

%default total
%unbound_implicits off

||| Factor only the missing lifecycle relation of an ordinary quiet row.
||| Provider and accumulator comparisons are guarded by actual target and
||| lifecycle reads respectively; neither asks for equality of installed
||| tables. Quietness will justify identifying the committed and target views.
public export
record L3R45QuietLifeFields
  {name, key, world, error : Type} {value : key -> Type}
  {deps : List key} {provision : CoeffectSpec key}
  (0 raw : NameBijection name)
  (0 lifeL, lifeR : Lifecycle key value world error name deps provision)
  (0 targetL, targetR : Maybe (View name deps)) where
  constructor MkL3R45QuietLifeFields
  0 targetPresenceAgreement : isJust targetL = isJust targetR
  0 targetProviderAgreement : (viewL, viewR : View name deps) ->
    targetL = Just viewL -> targetR = Just viewR -> ViewRelatedBy raw viewL viewR
  0 activeAccumulatorAgreement :
    (undoL, undoR : LocalState key value world provision -> LocalState key value world provision) ->
    (viewL, viewR : View name deps) -> lifeL = Active undoL viewL -> lifeR = Active undoR viewR ->
    AccumulatorRelated undoL undoR
