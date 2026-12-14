module DGamma.L2R60RegisteredContinuationRead

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R27Program

%default total
%unbound_implicits off

||| Inspect a nonterminal suffix of the actual finite registration program.
||| Every reachable callback (including future continuations) is a native
||| registration step with no capability or local-table-dependent result.
export
0 registeredContinuationRead : (tags : List Nat) ->
  (step : StepEffect Bool (\_ => Unit) Unit String [] (MkCoeffectSpec [] UniqueNil)) ->
  (rest : List (StepEffect Bool (\_ => Unit) Unit String [] (MkCoeffectSpec [] UniqueNil))) ->
  ReachableSuffix (map registeredStep tags) (step :: rest) ->
  (tag : Nat ** later : List Nat ** (step = registeredStep tag, rest = map registeredStep later))
registeredContinuationRead [] step rest witness impossible
registeredContinuationRead (tag :: later) _ _ SuffixHere = (tag ** later ** (Refl, Refl))
registeredContinuationRead (_ :: later) step rest (SuffixLater suffix) = registeredContinuationRead later step rest suffix
