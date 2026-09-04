module

def Eq.substt {α : Sort u} {motive : α → Sort v} {a b : α} : a = b → motive a → motive b
  | Eq.refl _ => fun x => x

public structure IsMonoid (α : Type u) where
  op : α → α → α
  op_assoc : ∀ {x y z}, op (op x y) z = op x (op y z)
  unit : α
  unit_left : ∀ {x}, op unit x = x
  unit_right : ∀ {x}, op x unit = x

open IsMonoid

public structure Monoid : Type (u + 1) where
  carrier  : Type u
  isMonoid : IsMonoid carrier

@[coe]
public abbrev Monoid.toCarrier : Monoid.{u} → Type u := Monoid.carrier

public instance : CoeSort Monoid.{u} (Type u) where
  coe := Monoid.toCarrier

@[coe]
public abbrev Monoid.toIsMonoid : (m : Monoid.{u}) → IsMonoid (m.toCarrier) := Monoid.isMonoid

public instance : CoeFun Monoid.{u} (fun m => IsMonoid (m.toCarrier)) where
  coe := Monoid.toIsMonoid

public abbrev Monoid.op := fun (m : Monoid) => m.toIsMonoid.op
public abbrev Monoid.unit := fun (m : Monoid) => m.toIsMonoid.unit

public structure IsPartialOrder (α : Type u) where
  leq : α → α → Prop
  leq_refl  : ∀ {x}, leq x x
  leq_anti  : ∀ {x y}, leq x y → leq y x → x = y
  leq_trans : ∀ {x y z}, leq x y → leq y z → leq x z

open IsPartialOrder

public structure Pos : Type (u + 1) where
  carrier : Type u
  isPartialOrder : IsPartialOrder carrier

@[coe]
public abbrev Pos.toCarrier : Pos.{u} → Type u :=
  Pos.carrier

public instance : CoeSort Pos.{u} (Type u) where
  coe := Pos.toCarrier

@[coe]
public abbrev Pos.toIsPartialOrder : (p : Pos.{u}) → IsPartialOrder (p.toCarrier) :=
  Pos.isPartialOrder

public instance : CoeFun Pos.{u} (fun p => IsPartialOrder (p.toCarrier)) where
  coe := Pos.toIsPartialOrder

public abbrev Pos.leq := fun (p : Pos) => p.toIsPartialOrder.leq

public structure IsPoMonoid (α : Type u) where
  isMonoid : IsMonoid α
  isPartialOrder : IsPartialOrder α
  op_mono_left : ∀ {x y z : α}, isPartialOrder.leq x y → isPartialOrder.leq (isMonoid.op x z) (isMonoid.op y z)
  op_mono_right : ∀ {x y z : α}, isPartialOrder.leq x y → isPartialOrder.leq (isMonoid.op z x) (isMonoid.op z y)

open IsPoMonoid

@[coe]
public abbrev IsPoMonoid.toIsMonoid : IsPoMonoid α → IsMonoid α :=
  IsPoMonoid.isMonoid

public instance : Coe (IsPoMonoid α) (IsMonoid α) where
  coe := IsPoMonoid.toIsMonoid

@[coe]
public abbrev IsPoMonoid.toIsPartialOrder : IsPoMonoid α → IsPartialOrder α :=
  IsPoMonoid.isPartialOrder

public instance : Coe (IsPoMonoid α) (IsPartialOrder α) where
  coe := IsPoMonoid.toIsPartialOrder

public structure PoMonoid : Type (u + 1) where
  carrier : Type u
  isPoMonoid : IsPoMonoid carrier

@[coe]
public abbrev PoMonoid.toCarrier : PoMonoid.{u} → Type u :=
  PoMonoid.carrier

public instance : CoeSort PoMonoid.{u} (Type u) where
  coe := PoMonoid.toCarrier

@[coe]
public abbrev PoMonoid.toIsPoMonoid : (p : PoMonoid.{u}) → IsPoMonoid (p.toCarrier) :=
  PoMonoid.isPoMonoid

@[coe]
public abbrev PoMonoid.toMonoid : PoMonoid.{u} → Monoid.{u} :=
  fun p => Monoid.mk p p.toIsPoMonoid.isMonoid

public instance : Coe PoMonoid.{u} Monoid.{u} where
  coe := PoMonoid.toMonoid

@[coe]
public abbrev PoMonoid.toPos : PoMonoid.{u} → Pos.{u} :=
  fun p => Pos.mk p p.toIsPoMonoid.isPartialOrder

public instance : Coe PoMonoid.{u} Pos.{u} where
  coe := PoMonoid.toPos

public abbrev PoMonoid.op := fun (m : PoMonoid) => m.toMonoid.op
public abbrev PoMonoid.unit := fun (m : PoMonoid) => m.toMonoid.unit
public abbrev PoMonoid.leq := fun (m : PoMonoid) => m.toPos.leq

public structure IsGrType (m : Pos) (α : m → Type u) : Type _ where
  coerce : ∀ {x y : m}, m.leq x y → α x → α y
  pres_refl : ∀ {x : m}, (p : m.leq x x) → ∀ v, coerce p v = v
  pres_trans : ∀ {x y z : m}, (p : m.leq x z) → (p1 : m.leq x y) → (p2: m.leq y z) → ∀ v, coerce p v = coerce p2 (coerce p1 v)

@[coe]
public abbrev IsGrType.toCoerce : IsGrType m α → (∀ {x y : m}, m.leq x y → α x → α y) :=
  IsGrType.coerce

public instance : Coe (IsGrType m α) (∀ {x y : m}, m.leq x y → α x → α y) where
  coe := IsGrType.toCoerce

public structure GrType.{u} (m : Pos.{v}) : Type (max (u + 1) v) where
  carrier : m → Type u
  isGrType : IsGrType m carrier

@[coe]
public abbrev GrType.toCarrier : GrType.{u} m → (m → Type u) :=
  GrType.carrier

public instance : Coe (GrType.{u} m) (m → Type u) where
  coe := GrType.toCarrier

namespace Graded
variable {m : PoMonoid.{w}}

public structure Sig (m : Type w) : Type (max (u + 1) w) where
  oper : Type u → Type u
  gr   : ∀ {α : Type u}, oper α → m

public class Monad (F : m → Type u → Type v) : Type (max w (max (u + 1) v)) where
  pure {α} : α → F m.unit α
  bind {e1 e2} {α β} : F e1 α → (α → F e2 β) → F (m.op e1 e2) β
  coerce {e1 e2} {α} : F e1 α → m.leq e1 e2 → F e2 α

public inductive Freer (S : Sig m) : m → Type q → Type _ where
  | leaf : α → Freer S m.unit α
  | node : ∀ {β}, (o : S.oper β) → (β → Freer S e α) → Freer S (m.op (S.gr o) e) α
  | weak : Freer S e1 α → m.leq e1 e2 → Freer S e2 α

public def Freer.bind {α β : Type q} : Freer S e1 α → (α → Freer S e2 β) → Freer S (m.op e1 e2) β
  | leaf a => fun f => Eq.substt (motive := fun x => Freer S x β) m.toMonoid.toIsMonoid.unit_left.symm (f a)
  | node o k => fun f => Eq.substt (motive := fun x => Freer S x β) m.toMonoid.toIsMonoid.op_assoc.symm (node o (fun b => (k b).bind f))
  | weak t h => fun f => weak (t.bind f) (m.toIsPoMonoid.op_mono_left h)

public instance {S : Sig m} : Monad (Freer S) where
  pure := Freer.leaf
  bind := Freer.bind
  coerce := Freer.weak
end Graded

/-
namespace FlexGraded

variable (m : PoMonoid.{w})

public class Monad (F : GrType.{u} m → m → Type v) : Type (max w (max (u + 1) v)) where
  pure {α : GrType.{u} m} : α.toCarrier e → F α e
  bind {e1 e2} {α β} : F α e1 → (∀ {e}, α.toCarrier e → F β e2) → F β (m.op e1 e2)
  coerce {e1 e2} {α} : F α e1 → m.leq e1 e2 → F α e2

end FlexGraded

  bind {e1 e2 : m} {α β : Type u} : F e1 α → (α → F e2 β) → F (Monoid.op e1 e2) β

-- Graded Monad, with subeffecting
public class GrMonad {m : Type w} [PoMonoid m] (F : m → Type u → Type v) : Type (max (max w (u + 1)) v) extends SGrMonad F where
  weaken {e1 e2 : m} {α : Type u} : F e1 α → PartialOrder.leq e1 e2 → F e2 α

-- "Strict" Flexibly-Graded Monad, no subeffecting
public class SFGrMonad {m : Type w} [Monoid m] (F : m → (m → Type u) → Type v) : Type (max (max w (u + 1)) v) where
  pure {α : m → Type u} {e : m} : α e → F e α
  bind {e1 e2 : m} {α β : m → Type u} : F e1 α → (∀ {e}, α e → F (Monoid.op e e2) β) → F (Monoid.op e1 e2) β

-- Flexibly-Graded Monad, with subeffecting
public class FGrMonad {m : Type w} [PoMonoid m] (F : m → (m → Type u) → Type v) : Type (max (max w (u + 1)) v) extends SFGrMonad F where
  weaken {e1 e2 : m} {α : m → Type u} : F e1 α → PartialOrder.leq e1 e2 → F e2 α

-- A category
public class Cat {K : Type u} (hom : K → K → Type v) : Type (max u v) where
  ident : (k : K) → hom k k
  comp {k1 k2 k3 : K} : hom k1 k2 → hom k2 k3 → hom k1 k3
  ident_left {f : hom k1 k2} : comp (ident k1) f = f
  ident_right {f : hom k1 k2} : comp f (ident k2) = f
  comp_assoc {f : hom k1 k2} {g : hom k2 k3} {h : hom k3 k4} : comp f (comp g h) = comp (comp f g) h

-- A partial-order enriched category
public class PosCat {K : Type u} (hom : K → K → Pos.{v}) : Type (max u v) where
  ident : (k : K) → hom k k
  comp {k1 k2 k3 : K} : hom k1 k2 → hom k2 k3 → hom k1 k3
  ident_left {f : hom k1 k2} : comp (ident k1) f = f
  ident_right {f : hom k1 k2} : comp f (ident k2) = f
  comp_assoc {f : hom k1 k2} {g : hom k2 k3} {h : hom k3 k4} : comp f (comp g h) = comp (comp f g) h
  comp_mono_left {k1 k2 k3} {f g : hom k1 k2} {h : hom k2 k3} : (hom k1 k2).leq f g → (hom k1 k3).leq (comp f h) (comp g h)
  comp_mono_right {k1 k2 k3} {h : hom k1 k2} {f g : hom k2 k3} : (hom k2 k3).leq f g → (hom k1 k3).leq (comp h f) (comp h g)

-- A category-graded monad, no subeffecting
public class CatGrMonad {K : Type w1} {hom : K → K → Type w2} [Cat hom]
                        (F : ∀ {k1 k2}, hom k1 k2 → Type u → Type v) : Type (max (max w1 w2) (max (u + 1) v)) where
  pure {k : K} {α : Type u} : α → F (Cat.ident k) α
  bind {k1 k2 k3 : K} {f : hom k1 k2} {g : hom k2 k3} {α β : Type u} : F f α → (α → F g β) → F (Cat.comp f g) β

-- A Pos-category graded monad, withsubeffecting
public class PosCatGrMonad {K : Type w1} {hom : K → K → Pos.{w2}} [PosCat hom]
                           (F : ∀ {k1 k2}, hom k1 k2 → Type u → Type v) : Type (max (max w1 w2) (max (u + 1) v)) where
  pure {k : K} {α : Type u} : α → F (PosCat.ident k) α
  bind {k1 k2 k3 : K} {f : hom k1 k2} {g : hom k2 k3} {α β : Type u} : F f α → (α → F g β) → F (PosCat.comp f g) β
  weaken {k1 k2 : K} {f g : hom k1 k2} {α : Type u} : F f α → (hom k1 k2).leq f g → F g α

-- Flexibly, category-graded monad, no subeffecting
public class FCatGrMonad {K : Type w1} {hom : K → K → Type w2} [Cat hom]
                         (F : ∀ {k1 k2}, hom k1 k2 → (∀ {k1 k2}, hom k1 k2 → Type u) → Type v) : Type (max (max w1 w2) (max (u + 1) v)) where
  pure {k : K} {α : ∀ {k1 k2}, hom k1 k2 → Type u} {f : hom k1 k2} : α f → F f α
  bind {k1 k2 k3 : K} {f : hom k1 k2} {g : hom k2 k3} {α β : ∀ {k1 k2}, hom k1 k2 → Type u} : F f α → (∀ {k1'} {h : hom k1' k2}, α h → F (Cat.comp h g) β) → F (Cat.comp f g) β

-- Flexibly, Pos-category-graded monad, with subeffecting
public class FPosCatGrMonad {K : Type w1} {hom : K → K → Pos.{w2}} [PosCat hom]
                            (F : ∀ {k1 k2}, hom k1 k2 → (∀ {k1 k2}, hom k1 k2 → Type u) → Type v) : Type (max (max w1 w2) (max (u + 1) v)) where
  pure {k : K} {α : ∀ {k1 k2}, hom k1 k2 → Type u} {f : hom k1 k2} : α f → F f α
  bind {k1 k2 k3 : K} {f : hom k1 k2} {g : hom k2 k3} {α β : ∀ {k1 k2}, hom k1 k2 → Type u} : F f α → (∀ {k1'} {h : hom k1' k2}, α h → F (PosCat.comp h g) β) → F (PosCat.comp f g) β
  weaken {k1 k2 : K} {f g : hom k1 k2} {α : ∀ {k1 k2}, hom k1 k2 → Type u} : F f α → (hom k1 k2).leq f g → F g α

public inductive Monad.Freer (O : Type u → Type v) (α : Type w) : Type (max (max (u + 1) v) w) where
  | leaf : α → Freer O α
  | node : ∀ {β}, O β → (β → Freer O α) → Freer O α

public def Monad.Freer.bind {O : Type u → Type v} : Freer O α → (α → Freer O β) → Freer O β
  | leaf a => fun f => f a
  | node o k => fun f => node o (fun b => (k b).bind f)

public instance {O : Type u → Type v} : Monad (Monad.Freer O) where
  pure := Monad.Freer.leaf
  bind := Monad.Freer.bind

public class GrSig (O : Type u → Type v) (m : Type w) [PoMonoid m] : Type _ where
  gr : ∀ {α}, O α → m

def Eq.substt {α : Sort u} {motive : α → Sort v} {a b : α} : a = b → motive a → motive b
  | Eq.refl _ => fun x => x

public inductive GrMonad.Freer (O : Type u → Type v) {m : Type q} [PoMonoid m] [GrSig O m] : m → Type w → Type _ where
  | leaf : α → Freer O unit α
  | node {e : m} : ∀ {β}, (o : O β) → (β → Freer O e α) → Freer O (op (GrSig.gr o) e) α
  | weak : Freer O e1 α → leq e1 e2 → Freer O e2 α

public def GrMonad.Freer.bind {O : Type u → Type v} {m : Type q} [PoMonoid m] [GrSig O m] {e1 e2 : m} : Freer O e1 α → (α → Freer O e2 β) → Freer O (op e1 e2) β
  | leaf a   => fun f => Eq.substt (motive := fun x => Freer O x β) unit_left.symm (f a)
  | node o k => fun f => Eq.substt (motive := fun x => Freer O x β) op_assoc.symm (node o (fun b => (k b).bind f))
  | weak m h => fun f => weak (m.bind f) (op_mono_left h)

public instance {O : Type u → Type v} {m : Type q} [PoMonoid m] [GrSig O m]: GrMonad (GrMonad.Freer O (m := m)) where
  pure   := GrMonad.Freer.leaf
  bind   := GrMonad.Freer.bind
  weaken := GrMonad.Freer.weak

public inductive FGrMonad.Freer (O : Type u → Type v) {m : Type q} [PoMonoid m] [GrSig O m] : m → (m → Type w) → Type _ where
  | leaf {e : m} : α e → Freer O e α
  | node {e : m} : ∀ {β}, (o : O β) → (β → Freer O e α) → Freer O (op (GrSig.gr o) e) α
  | weak : Freer O e1 α → leq e1 e2 → Freer O e2 α

public def FGrMonad.Freer.bind {O : Type u → Type v} {m : Type q} [PoMonoid m] [GrSig O m] {e1 e2 : m} : Freer O e1 α → (∀ {e}, α e → Freer O (op e e2) β) → Freer O (op e1 e2) β
  | leaf a   => fun f => f a
  | node o k => fun f => Eq.substt (motive := fun x => GrFreer O x β) op_assoc.symm (node o (fun b => (k b).bind f))
  | weak m h => fun f => weak (m.bind f) (op_mono_left h)

public instance {O : Type u → Type v} {m : Type q} [PoMonoid m] [GrSig O m]: FGrMonad (FGrMonad.Freer O (m := m)) where
  pure   := FGrMonad.Freer.leaf
  bind   := FGrMonad.Freer.bind
  weaken := FGrMonad.Freer.weak

-/
