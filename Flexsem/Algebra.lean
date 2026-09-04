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

public abbrev Monoid.op := fun (m : Monoid) => m.isMonoid.op
public abbrev Monoid.unit := fun (m : Monoid) => m.isMonoid.unit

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

public abbrev Pos.leq := fun (p : Pos) => p.isPartialOrder.leq

public structure IsPoMonoid (α : Type u) where
  isMonoid : IsMonoid α
  isPartialOrder : IsPartialOrder α
  op_mono_left : ∀ {x y z : α}, isPartialOrder.leq x y → isPartialOrder.leq (isMonoid.op x z) (isMonoid.op y z)
  op_mono_right : ∀ {x y z : α}, isPartialOrder.leq x y → isPartialOrder.leq (isMonoid.op z x) (isMonoid.op z y)

open IsPoMonoid

public structure PoMonoid : Type (u + 1) where
  carrier : Type u
  isPoMonoid : IsPoMonoid carrier

@[coe]
public abbrev PoMonoid.toCarrier : PoMonoid.{u} → Type u :=
  PoMonoid.carrier

public instance : CoeSort PoMonoid.{u} (Type u) where
  coe := PoMonoid.toCarrier

public abbrev PoMonoid.op := fun (m : PoMonoid) => m.isPoMonoid.isMonoid.op
public abbrev PoMonoid.unit := fun (m : PoMonoid) => m.isPoMonoid.isMonoid.unit
public abbrev PoMonoid.leq := fun (m : PoMonoid) => m.isPoMonoid.isPartialOrder.leq

