module DGamma.CP5L3R4ObservedChild

import DGamma.Calculus
import DGamma.Coeffects
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect the actual registry. Return either its exact no-child equation
||| or a genuine lookup-indexed child, using the registry's intrinsic unique
||| keys to rule out shadowing by an earlier row.
export
0 l3r4ReadOriginalChild :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (parent : name) ->
  (fibers : Registry name key value world error) ->
  Either (hasChild {name} {key} {value} {world} {error} @{nameEq} parent fibers = False)
    (child : name ** fiber : Fiber name key value world error **
      (lookupFiber {name} {key} {value} {world} {error} @{nameEq} child fibers = Just fiber,
       fiberParent fiber = ChildOf parent))
l3r4ReadOriginalChild {name} {key} {world} {error} {value} nameEq parent (MkCoeffectContext entries unique) =
  readRows entries unique
  where
    0 headAt : (at : name) -> (fiber : Fiber name key value world error) ->
      (rest : List (Binding name (FiberAt name key value world error))) ->
      (observed : Dec (at = at)) -> (0 readback : decEq @{nameEq} at at = observed) ->
      lookupEntries @{nameEq} {value = FiberAt name key value world error} at (Bind at fiber :: rest) = Just fiber
    headAt at fiber rest (Yes exact) readback = rewrite readback in case exact of Refl => Refl
    headAt at fiber rest (No distinct) readback = void (distinct Refl)

    0 tailAt : (at, headName : name) -> (headFiber : Fiber name key value world error) ->
      (rest : List (Binding name (FiberAt name key value world error))) ->
      (observed : Dec (at = headName)) -> (0 readback : decEq @{nameEq} at headName = observed) ->
      (0 distinct : Not (at = headName)) ->
      lookupEntries @{nameEq} {value = FiberAt name key value world error} at (Bind headName headFiber :: rest) =
      lookupEntries @{nameEq} {value = FiberAt name key value world error} at rest
    tailAt at headName headFiber rest (Yes exact) readback distinct = void (distinct exact)
    tailAt at headName headFiber rest (No _) readback distinct = rewrite readback in Refl

    0 readHead : (child : name) -> (fiber : Fiber name key value world error) ->
      Either (isChildOf {name} {key} {value} {world} {error} @{nameEq} parent (Bind child fiber) = False)
        (fiberParent fiber = ChildOf parent)
    readHead child (MkFiber component Root retired table life) = Left Refl
    readHead child (MkFiber component (ChildOf other) retired table life) =
      compareParent (decEq @{nameEq} parent other) Refl
      where
        0 compareParent : (observed : Dec (parent = other)) -> (0 readback : decEq @{nameEq} parent other = observed) ->
          Either (isChildOf {name} {key} {value} {world} {error} @{nameEq} parent
            (Bind child (MkFiber component (ChildOf other) retired table life)) = False)
            (ChildOf other = ChildOf parent)
        compareParent (Yes same) readback = Right (cong ChildOf (sym same))
        compareParent (No _) readback = Left (rewrite readback in Refl)

    0 readRows : (rows : List (Binding name (FiberAt name key value world error))) ->
      (0 uniq : UniqueKeys (bindingKeys rows)) ->
      Either (hasChildIn {name} {key} {value} {world} {error} @{nameEq} parent rows = False)
        (child : name ** fiber : Fiber name key value world error **
          (lookupEntries @{nameEq} {value = FiberAt name key value world error} child rows = Just fiber,
           fiberParent fiber = ChildOf parent))
    readRows [] UniqueNil = Left Refl
    readRows (Bind at fiber :: rest) (UniqueCons noShadow tailUnique) =
      case readHead at fiber of
        Right relation => Right (at ** fiber ** (headAt at fiber rest (decEq @{nameEq} at at) Refl, relation))
        Left headNone =>
          case readRows rest tailUnique of
            Left tailNone => Left (rewrite headNone in tailNone)
            Right (child ** foundFiber ** (found, relation)) =>
              Right (child ** foundFiber **
                (trans (tailAt child at fiber rest (decEq @{nameEq} child at) Refl
                  (\same => noShadow (replace {p = \n => Elem n (bindingKeys rest)} same
                    (lookupJustElem @{nameEq} {value = FiberAt name key value world error} child rest foundFiber found))))
                  found, relation))
