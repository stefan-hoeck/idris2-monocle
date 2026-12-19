module Derive.Lens

import public Derive.Lens.Options
import public Language.Reflection.Util

%default total

parameters (o : LensOptions)
  lname : Name -> Name
  lname n = UN $ Basic (o.fieldName $ nameStr n)

  lclaim : Visibility -> ParamTypeInfo -> BoundArg 0 RegularNamed -> Decl
  lclaim vis p (BA x _ _) =
    let arg := p.applied
        tpe := piAll `(Lens' ~(arg) ~(x.type)) p.implicits
     in simpleClaim vis (lname $ argName x) tpe

  app : BoundArg 0 RegularNamed -> BoundArg 1 RegularNamed -> TTImp
  app (BA x _ _) (BA y [n] _) = if argName x == argName y then `(x) else var n

  ldef : Con n vs -> BoundArg 0 RegularNamed -> Decl
  ldef c b0@(BA x _ _) =
    let fld := argName x
        nme := lname fld
        u   := iCase `(y) implicitFalse [mapArgs regularNamed id (app b0) c]
     in def nme [patClause (var nme) `(lens ~(var fld) $ \x,y => ~(u))]


  ||| Generate monomorphic lenses for a record type.
  export
  LensesVisO : Visibility -> List Name -> ParamTypeInfo -> Res (List TopLevel)
  LensesVisO vis nms p = case p.info.cons of
    [c] => Right (lenses c c.args)
    _   => Left "Lenses can only be derived for record types"
    where
      lenses : Con n vs -> Vect m Arg -> List TopLevel
      lenses c args =
        map (\x => TL (lclaim vis p x) (ldef c x)) (boundArgs regularNamed args []) <>> []

  ||| Alias for `LensesVisO Public`
  export %inline
  LensesO : List Name -> ParamTypeInfo -> Res (List TopLevel)
  LensesO = LensesVisO Public

||| Alias for `LensesVisO defaultOptions`
export %inline
LensesVis : Visibility -> List Name -> ParamTypeInfo -> Res (List TopLevel)
LensesVis = LensesVisO defaultOptions

||| Alias for `LensesVis Public`
export %inline
Lenses : List Name -> ParamTypeInfo -> Res (List TopLevel)
Lenses = LensesVis Public
