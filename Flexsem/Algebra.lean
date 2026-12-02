module

/-!
# Grade algebras

Partial orders, partially ordered monoids (the grades of `GrMonadicPCF`), and categories
enriched in partial orders, whose composition is monotone in each argument (the grades of
`TGrMonadicPCF` and `TPCGrMonadicPCF`).
-/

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
  op : α → α → α
  op_assoc : ∀ {x y z}, op (op x y) z = op x (op y z)
  unit : α
  unit_left : ∀ {x}, op unit x = x
  unit_right : ∀ {x}, op x unit = x
  leq : α → α → Prop
  leq_refl  : ∀ {x}, leq x x
  leq_anti  : ∀ {x y}, leq x y → leq y x → x = y
  leq_trans : ∀ {x y z}, leq x y → leq y z → leq x z
  op_mono_left : ∀ {x y z : α}, leq x y → leq (op x z) (op y z)
  op_mono_right : ∀ {x y z : α}, leq x y → leq (op z x) (op z y)

open IsPoMonoid

public structure PoMonoid : Type (u + 1) where
  carrier : Type u
  isPoMonoid : IsPoMonoid carrier

@[coe]
public abbrev PoMonoid.toCarrier : PoMonoid.{u} → Type u :=
  PoMonoid.carrier

public instance : CoeSort PoMonoid.{u} (Type u) where
  coe := PoMonoid.toCarrier

public abbrev PoMonoid.op := fun (m : PoMonoid) => m.isPoMonoid.op
public abbrev PoMonoid.unit := fun (m : PoMonoid) => m.isPoMonoid.unit
public abbrev PoMonoid.leq := fun (m : PoMonoid) => m.isPoMonoid.leq

public structure IsPosCat (α : Type u) where
  hom : α → α → Pos.{v}
  comp : hom a1 a2 → hom a2 a3 → hom a1 a3
  comp_assoc : ∀ {x : hom a1 a2} {y : hom a2 a3} {z : hom a3 a4}, comp (comp x y) z = comp x (comp y z)
  comp_mono_left : ∀ {x y : hom a1 a2} {z : hom a2 a3}, (hom a1 a2).leq x y → (hom a1 a3).leq (comp x z) (comp y z)
  comp_mono_right : ∀ {z : hom a1 a2} {x y : hom a2 a3}, (hom a2 a3).leq x y → (hom a1 a3).leq (comp z x) (comp z y)
  ident : (a : α) → hom a a
  ident_left : ∀ {x : hom a1 a2}, comp (ident a1) x = x
  ident_right : ∀ {x : hom a1 a2}, comp x (ident a2) = x

open IsPosCat

public structure PosCat : Type (u + 1) where
  carrier  : Type u
  isPosCat : IsPosCat carrier

@[coe]
public abbrev PosCat.toCarrier : PosCat.{u} → Type u :=
  PosCat.carrier

public instance : CoeSort PosCat.{u} (Type u) where
  coe := PosCat.toCarrier

public abbrev PosCat.hom (m : PosCat) : m.carrier → m.carrier → Pos := m.isPosCat.hom
public abbrev PosCat.comp (m : PosCat) {k1 k2 k3 : m.carrier} : m.hom k1 k2 → m.hom k2 k3 → m.hom k1 k3 := m.isPosCat.comp
public abbrev PosCat.ident (m : PosCat) : (a : m.carrier) → m.hom a a := m.isPosCat.ident
