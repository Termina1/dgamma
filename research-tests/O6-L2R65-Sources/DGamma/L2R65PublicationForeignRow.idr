module DGamma.L2R65PublicationForeignRow

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R53NativePublisher

%default total
%unbound_implicits off

||| Both real lifecycle edges of the R54 publisher preserve a foreign row.
||| The post-Finish state is the publisher's own reached state.
export
0 publicationForeignRow : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (life : PublishedRootLife 5 False start) -> (other : Nat) -> (0 apart : Not (other = 5)) ->
  lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} other (registry (pubEnd life)) =
  lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} other (registry start)
publicationForeignRow {start} life other apart =
  trans (systemLocalUpdateForeign (fst fixtureDictionaries) other 5 apart (pubOpened life) (pubEnd life)
    (applyActionLocalUpdate (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LAdvance 5) (pubOpened life) (pubEnd life) LFinishTag
      (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
        (LAdvance 5) (pubOpened life) (pubEnd life) LFinishTag (pubFinished life))))
    (systemLocalUpdateForeign (fst fixtureDictionaries) other 5 apart start (pubOpened life)
      (applyActionLocalUpdate (fst fixtureDictionaries) (snd fixtureDictionaries)
        (LBegin 5) start (pubOpened life) LBeginTag
        (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
          (LBegin 5) start (pubOpened life) LBeginTag (pubBegan life))))
