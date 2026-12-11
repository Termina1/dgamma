module DGamma.R227ContextSites

import DGamma.CP3
import DGamma.Coeffects
import DGamma.CP5O19ReachedBlocksSpike
import Data.List
import Data.List.Elem
import Data.Nat

%default total
%unbound_implicits off

||| Preserve the selected original occurrence when extending the leading list.
public export
0 contextRaiseSite : {name : Type} -> {front, back : List name} -> {left, right, actor : name} ->
  (head : name) -> O19SwapSite front left right back actor ->
  O19SwapSite (head :: front) left right back actor
contextRaiseSite head (O19SiteBefore member) = O19SiteBefore (There member)
contextRaiseSite head O19SiteRight = O19SiteRight
contextRaiseSite head O19SiteLeft = O19SiteLeft
contextRaiseSite head (O19SiteAfter member) = O19SiteAfter member

||| Position alone selects the native band. Equal labels are not conflated.
public export
0 contextSite : {name : Type} -> (front : List name) -> (left, right : name) ->
  (back : List name) -> {actor : name} -> Elem actor (front ++ (right :: left :: back)) ->
  O19SwapSite front left right back actor
contextSite [] left right back Here = O19SiteRight
contextSite [] left right back (There Here) = O19SiteLeft
contextSite [] left right back (There (There member)) = O19SiteAfter member
contextSite (head :: rest) left right back Here = O19SiteBefore Here
contextSite (head :: rest) left right back (There member) =
  contextRaiseSite head (contextSite rest left right back member)

||| Canonical injection of an exact member after an arbitrary prefix.
public export
0 contextAfterPrefix : {name : Type} -> (front : List name) ->
  {back : List name} -> {actor : name} -> Elem actor back -> Elem actor (front ++ back)
contextAfterPrefix [] member = member
contextAfterPrefix (_ :: rest) member = There (contextAfterPrefix rest member)

||| The canonical reached right member selects the moved-right slot.
public export
0 contextClassifiesRight : {name : Type} -> (front : List name) -> (left, right : name) ->
  (back : List name) -> contextSite front left right back (contextAfterPrefix front {back = right :: left :: back} Here) = O19SiteRight
contextClassifiesRight [] left right back = Refl
contextClassifiesRight (head :: tail) left right back =
  cong (contextRaiseSite head) (contextClassifiesRight tail left right back)

||| The canonical reached left member selects the moved-left slot.
public export
0 contextClassifiesLeft : {name : Type} -> (front : List name) -> (left, right : name) ->
  (back : List name) -> contextSite front left right back (contextAfterPrefix front {back = right :: left :: back} (There Here)) = O19SiteLeft
contextClassifiesLeft [] left right back = Refl
contextClassifiesLeft (head :: tail) left right back =
  cong (contextRaiseSite head) (contextClassifiesLeft tail left right back)

||| Round trip for the explicitly transported membership, not uniqueness of Elem proofs.
public export
0 contextRestoreElem : {name : Type} -> {a, b : List name} -> {actor : name} ->
  (order : a = b) -> (member : Elem actor b) ->
  replace {p = Elem actor} order (replace {p = Elem actor} (sym order) member) = member
contextRestoreElem Refl member = Refl

||| Interpret the four structural slots in a single typed family of windows.
public export
0 contextWindowForSite : {name : Type} -> {front, back : List name} -> {left, right, actor : name} ->
  {window : name -> Type} ->
  ((n : name) -> Elem n front -> window n) -> window right -> window left ->
  ((n : name) -> Elem n back -> window n) -> O19SwapSite front left right back actor -> window actor
contextWindowForSite {actor} before _ _ _ (O19SiteBefore member) = before actor member
contextWindowForSite _ right _ _ O19SiteRight = right
contextWindowForSite _ _ left _ O19SiteLeft = left
contextWindowForSite {actor} _ _ _ after (O19SiteAfter member) = after actor member

||| Feasible relative sites. This classification alone says nothing about
||| physical disjointness; same-band cases keep the original ordered witness.
public export
data ContextForwardSites : {name : Type} -> {front, back : List name} ->
  {left, right, early, late : name} -> O19SwapSite front left right back early ->
  O19SwapSite front left right back late -> Type where
  ContextFrontFront : {name : Type} -> {front, back : List name} -> {left, right : name} ->
    {early, late : name} -> (first : Elem early front) -> (last : Elem late front) -> (ordered : BeforeIn early late (front ++ (right :: left :: back))) ->
    ContextForwardSites {front} {back} {left} {right} (O19SiteBefore first) (O19SiteBefore last)
  ContextFrontRight : {name : Type} -> {front, back : List name} -> {left, right : name} ->
    {early : name} -> (first : Elem early front) ->
    ContextForwardSites {front} {back} {left} {right} (O19SiteBefore first) O19SiteRight
  ContextFrontLeft : {name : Type} -> {front, back : List name} -> {left, right : name} ->
    {early : name} -> (first : Elem early front) ->
    ContextForwardSites {front} {back} {left} {right} (O19SiteBefore first) O19SiteLeft
  ContextFrontTail : {name : Type} -> {front, back : List name} -> {left, right : name} ->
    {early, late : name} -> (first : Elem early front) -> (last : Elem late back) ->
    ContextForwardSites {front} {back} {left} {right} (O19SiteBefore first) (O19SiteAfter last)
  ContextRightLeft : {name : Type} -> {front, back : List name} -> {left, right : name} ->
    ContextForwardSites {front} {back} {left} {right} O19SiteRight O19SiteLeft
  ContextRightTail : {name : Type} -> {front, back : List name} -> {left, right : name} ->
    {late : name} -> (last : Elem late back) ->
    ContextForwardSites {front} {back} {left} {right} O19SiteRight (O19SiteAfter last)
  ContextLeftTail : {name : Type} -> {front, back : List name} -> {left, right : name} ->
    {late : name} -> (last : Elem late back) ->
    ContextForwardSites {front} {back} {left} {right} O19SiteLeft (O19SiteAfter last)
  ContextTailTail : {name : Type} -> {front, back : List name} -> {left, right : name} ->
    {early, late : name} -> (first : Elem early back) -> (last : Elem late back) -> (ordered : BeforeIn early late (front ++ (right :: left :: back))) ->
    ContextForwardSites {front} {back} {left} {right} (O19SiteAfter first) (O19SiteAfter last)

||| Use true enumeration uniqueness only to reject reversed/equal positions.
export
0 contextForwardSites : {name : Type} -> (front : List name) -> (left, right : name) ->
  (back : List name) -> {early, late : name} -> UniqueKeys (front ++ (right :: left :: back)) ->
  (earlier : O19SwapSite front left right back early) -> (later : O19SwapSite front left right back late) ->
  BeforeIn early late (front ++ (right :: left :: back)) -> ContextForwardSites earlier later
contextForwardSites _ _ _ _ _ (O19SiteBefore first) (O19SiteBefore last) ordered = ContextFrontFront first last ordered
contextForwardSites _ _ _ _ _ (O19SiteBefore first) O19SiteRight _ = ContextFrontRight first
contextForwardSites _ _ _ _ _ (O19SiteBefore first) O19SiteLeft _ = ContextFrontLeft first
contextForwardSites _ _ _ _ _ (O19SiteBefore first) (O19SiteAfter last) _ = ContextFrontTail first last
contextForwardSites front left right back unique O19SiteRight (O19SiteBefore last) ordered =
  void (o19BeforeAsymmetric unique ordered (o19BeforeAcrossAppend front (right :: left :: back) last Here))
contextForwardSites _ _ _ _ unique O19SiteRight O19SiteRight ordered = void (o19BeforeAsymmetric unique ordered ordered)
contextForwardSites _ _ _ _ _ O19SiteRight O19SiteLeft _ = ContextRightLeft
contextForwardSites _ _ _ _ _ O19SiteRight (O19SiteAfter last) _ = ContextRightTail last
contextForwardSites front left right back unique O19SiteLeft (O19SiteBefore last) ordered =
  void (o19BeforeAsymmetric unique ordered (o19BeforeAcrossAppend front (right :: left :: back) last (There Here)))
contextForwardSites front _ _ _ unique O19SiteLeft O19SiteRight ordered =
  void (o19BeforeAsymmetric unique ordered (o19BeforeInPrepend front (BeforeHere Here)))
contextForwardSites _ _ _ _ unique O19SiteLeft O19SiteLeft ordered = void (o19BeforeAsymmetric unique ordered ordered)
contextForwardSites _ _ _ _ _ O19SiteLeft (O19SiteAfter last) _ = ContextLeftTail last
contextForwardSites front left right back unique (O19SiteAfter first) (O19SiteBefore last) ordered =
  void (o19BeforeAsymmetric unique ordered (o19BeforeAcrossAppend front (right :: left :: back) last (There (There first))))
contextForwardSites front _ _ _ unique (O19SiteAfter first) O19SiteRight ordered =
  void (o19BeforeAsymmetric unique ordered (o19BeforeInPrepend front (BeforeHere (There first))))
contextForwardSites front _ _ _ unique (O19SiteAfter first) O19SiteLeft ordered =
  void (o19BeforeAsymmetric unique ordered (o19BeforeInPrepend front (BeforeThere (BeforeHere first))))
contextForwardSites _ _ _ _ _ (O19SiteAfter first) (O19SiteAfter last) ordered = ContextTailTail first last ordered
