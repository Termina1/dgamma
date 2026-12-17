module DGamma.L2R59PublisherRosterTotality

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R35LeafSuffix
import DGamma.L2R53NativePublisher
import DGamma.L2R53TotalChecker
import DGamma.L2R54PublicationTape
import DGamma.L2R56PublisherSingleton
import DGamma.L2R57ChildLife
import DGamma.L2R58PublisherChildRoster

%default total
%unbound_implicits off

||| Compose CP3 component totality over all edges of the actual checked
||| publisher/Child3 roster and its prefix. The two owned-table readbacks
||| and the Child3 check belong to their own native life witnesses.
export
0 publisherRosterTotality : {0 initial, cut : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (past : Transitions initial cut) ->
  (0 before : TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries) past) ->
  (firstLife : PublishedRootLife 5 False cut) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  (life : ChildThreeLife (pubEnd secondLife)) ->
  TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
      (publisherChildLeafRoster firstLife secondLife life)))
publisherRosterTotality {cut} past before firstLife secondLife life =
  appendComponentTotality (fst fixtureDictionaries) (snd fixtureDictionaries) past entire before enough
  where
    0 fourAndChild : Transitions (pubEnd firstLife) (childReached life)
    fourAndChild = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LeafLifeThen 4 (pubBegan secondLife) (pubFinished secondLife) (childPair life))

    0 lastEnough : TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries) fourAndChild
    lastEnough = appendComponentTotality (fst fixtureDictionaries) (snd fixtureDictionaries)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childPair life))
      (pubTotal secondLife) (childTotal life)

    0 entire : Transitions cut (childReached life)
    entire = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherChildLeafRoster firstLife secondLife life)

    0 enough : TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries) entire
    enough = appendComponentTotality (fst fixtureDictionaries) (snd fixtureDictionaries)
      (rootFivePublicationTape firstLife) fourAndChild (pubTotal firstLife) lastEnough
