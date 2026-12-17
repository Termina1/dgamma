module DGamma.L2R56PublisherForeignPair

import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R53NativePublisher

%default total
%unbound_implicits off

||| Exact register-row locality across both publisher lives for a name
||| distinct from the two actual lifecycle actors. This is not a trace
||| independence criterion or a transport of relations between traces.
export
0 foreignAcrossPublishers : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (wanted : Nat) -> (0 notFive : Not (wanted = 5)) -> (0 notFour : Not (wanted = 4)) ->
  (firstLife : PublishedRootLife 5 False start) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  lookupFiber {name = Nat} {key = Bool} {value = (\_ => Unit)} {world = Unit} {error = String}
    @{fst fixtureDictionaries} wanted (registry (pubEnd secondLife)) =
  lookupFiber {name = Nat} {key = Bool} {value = (\_ => Unit)} {world = Unit} {error = String}
    @{fst fixtureDictionaries} wanted (registry start)
foreignAcrossPublishers wanted notFive notFour firstLife secondLife =
  trans (across 4 notFour secondLife) (across 5 notFive firstLife)
  where
    0 across : {key : Bool} -> {source : SystemState Nat Bool (\_ => Unit) Unit String} ->
      (actor : Nat) -> (0 distinct : Not (wanted = actor)) ->
      (life : PublishedRootLife actor key source) ->
      lookupFiber {name = Nat} {key = Bool} {value = (\_ => Unit)} {world = Unit} {error = String}
        @{fst fixtureDictionaries} wanted (registry (pubEnd life)) =
      lookupFiber {name = Nat} {key = Bool} {value = (\_ => Unit)} {world = Unit} {error = String}
        @{fst fixtureDictionaries} wanted (registry source)
    across {source} actor distinct life = trans
      (systemLocalUpdateForeign (fst fixtureDictionaries) wanted actor distinct (pubOpened life) (pubEnd life)
        (applyActionLocalUpdate (fst fixtureDictionaries) (snd fixtureDictionaries)
          (LAdvance actor) (pubOpened life) (pubEnd life) LFinishTag
          (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
            (LAdvance actor) (pubOpened life) (pubEnd life) LFinishTag (pubFinished life))))
      (systemLocalUpdateForeign (fst fixtureDictionaries) wanted actor distinct source (pubOpened life)
        (applyActionLocalUpdate (fst fixtureDictionaries) (snd fixtureDictionaries)
          (LBegin actor) source (pubOpened life) LBeginTag
          (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
            (LBegin actor) source (pubOpened life) LBeginTag (pubBegan life))))
