module DGamma.R221PairReadEvidence

%default total
%unbound_implicits off

||| Add evidence for the occurrence already selected by the coordinate law.
||| Keep the dependent elimination abstract from either concrete trace.
export
0 r221ExtendLocatedEvidence :
  {arrival : Type} -> {coordinate, sameTag, extra : arrival -> Type} ->
  (found : (hit : arrival ** (coordinate hit, sameTag hit))) ->
  ((hit : arrival) -> coordinate hit -> extra hit) ->
  (hit : arrival ** (coordinate hit, sameTag hit, extra hit))
r221ExtendLocatedEvidence (hit ** (coordinateExact, tagExact)) verify =
  (hit ** (coordinateExact, tagExact, verify hit coordinateExact))
