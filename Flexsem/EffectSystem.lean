module

/-!
# An effect system

The same construction for a direct-style λ-calculus with booleans and operations
`op o : bool → bool`.

* `Base`, without effects. `Tm.step` sends a closed term to a tree in the free monad
  `Free O`, whose nodes are operation calls branching on a boolean answer and whose
  leaves are the reducts. `Tm.stepn` iterates it.
* `Eff`, a type-and-effect system. A term `Tm O Γ A e` has an effect `e` in a partially
  ordered monoid, arrows carry a latent effect, and `sub` is subeffecting. The trees
  `Free O P e` are graded by the same monoid, and `Tm.step` preserves the effect.

The tests run both on a memory example, whose effects are languages of traces ordered
by inclusion.
-/

-- Without Effects
namespace Base

-------------------- Syntax

inductive Ty : Type where
  | bool : Ty
  | arr : Ty → Ty → Ty

def Ctx : Type := List Ty
def Ctx.ext : Ctx → Ty → Ctx := fun Γ A => A :: Γ

inductive Var : Ctx → Ty → Type where
| vq {Γ : Ctx} : Var (Γ.ext A) A
| vp {Γ : Ctx} : Var Γ A → Var (Γ.ext B) A

inductive Tm (O : Type) : Ctx → Ty → Type where
  -- Γ, x : A, Δ ⊢ x : A
  | var : Var Γ A → Tm O Γ A
  -- Γ ⊢ true : bool and Γ ⊢ false : bool
  | cst : Bool → Tm O Γ Ty.bool
  -- Γ ⊢ if t then u else r : A
  | ife : Tm O Γ Ty.bool → Tm O Γ A → Tm O Γ A → Tm O Γ A
  -- Γ ⊢ lam (x : A). t : A => B
  | lam : Tm O (Γ.ext A) B → Tm O Γ (Ty.arr A B)
  -- Γ ⊢ t u : B
  | app : Tm O Γ (Ty.arr A B) → Tm O Γ A → Tm O Γ B
  -- Γ ⊢ o t : bool
  | op  : (o : O) → Tm O Γ Ty.bool → Tm O Γ Ty.bool
  -- Γ ⊢ let x := t in u : B
  | bnd : Tm O Γ A → Tm O (Γ.ext A) B → Tm O Γ B

-------------------- Substitution

def Ren (Γ Δ : Ctx): Type := ∀ {A}, Var Δ A → Var Γ A
def Ren.id : Ren Γ Γ := fun v => v
def Ren.p : Ren Γ Δ → Ren (Γ.ext A) (Δ.ext A) :=
  fun σ _ v => match v with | Var.vq => Var.vq | Var.vp x => Var.vp (σ x)
def Ren.wk : Ren (Γ.ext A) Γ := Var.vp

def Tm.rename : Tm O Δ A → Ren Γ Δ → Tm O Γ A
  | var v => fun σ => var (σ v)
  | cst b => fun _ => cst b
  | ife t u v => fun σ => ife (t.rename σ) (u.rename σ) (v.rename σ)
  | lam t => fun σ => lam (t.rename σ.p)
  | app t u => fun σ => app (t.rename σ) (u.rename σ)
  | op o t => fun σ => op o (t.rename σ)
  | bnd t u => fun σ => bnd (t.rename σ) (u.rename σ.p)

def Subst (O : Type) (Γ Δ : Ctx) : Type := ∀ {A}, Var Δ A → Tm O Γ A

def Subst.id : Subst O Γ Γ := Tm.var
def Subst.wk : Subst O (Γ.ext A) Γ := Tm.var ∘ Var.vp
def Subst.p  : Subst O Γ Δ → Subst O (Γ.ext A) (Δ.ext A) :=
  fun σ _ v => match v with | Var.vq => Tm.var Var.vq | Var.vp x => (σ x).rename Ren.wk
def Subst.ext : Subst O Γ Δ → Tm O Γ A → Subst O Γ (Δ.ext A) :=
  fun σ t _ v => match v with | Var.vq => t | Var.vp x => σ x

def Tm.subst : Tm O Δ A → Subst O Γ Δ → Tm O Γ A
  | var v => fun σ => σ v
  | cst b => fun _ => cst b
  | ife t u v => fun σ => ife (t.subst σ) (u.subst σ) (v.subst σ)
  | lam t => fun σ => lam (t.subst σ.p)
  | app t u => fun σ => app (t.subst σ) (u.subst σ)
  | op o t => fun σ => op o (t.subst σ)
  | bnd t u => fun σ => bnd (t.subst σ) (u.subst σ.p)

def Tm.beta : Tm O (Γ.ext A) B → Tm O Γ A → Tm O Γ B :=
  fun t u => t.subst (Subst.id.ext u)

-------------------- Free monad

inductive Free (O : Type) (α : Type) : Type where
  | leaf : α → Free O α
  | node : O → Bool → Free O α → Free O α → Free O α

def Free.bind {α β} : Free O α → (α → Free O β) → Free O β
  | leaf a => fun f => f a
  | node o b l r => fun f => node o b (l.bind f) (r.bind f)

instance {O : Type} : Monad (Free O) where
  pure := Free.leaf
  bind := Free.bind

def Free.run : O → Bool → Free O (Tm O Γ Ty.bool) :=
  fun o b => node o b (pure (Tm.cst true)) (pure (Tm.cst false))

-------------------- Small-step

-- We must assume h = [] because Lean termination checker is weak
def Tm.step (h : Γ = []) : Tm O Γ A → Free O (Tm O Γ A)
  | var v => match v with | Var.vq => nomatch h | Var.vp _ => nomatch h
  | cst b => pure (cst b)
  | ife (cst true) u _ => pure u
  | ife (cst false) _ v => pure v
  | ife t u v => (t.step h) >>= fun t' => pure (ife t' u v)
  | lam t => pure (lam t)
  | app (lam t) u => pure (t.beta u)
  | app t u => (t.step h) >>= fun t' => pure (app t' u)
  | op o (cst b) => Free.run o b
  | op o t => (t.step h) >>= fun t' => pure (op o t')
  | bnd (cst b) u => pure (u.beta (cst b))
  | bnd (lam t) u => pure (u.beta (lam t))
  | bnd t u => (t.step h) >>= fun t' => pure (bnd t' u)

-- Multistep Iteration
def Tm.stepn : Nat → Tm O [] A → Free O (Tm O [] A)
  | 0 => fun t => pure t
  | n+1 => fun t => t.stepn n >>= fun t' => t'.step (Eq.refl _)

end Base

section TestBase

abbrev Addr := Nat

inductive Mem : Type where
  -- Write value to address
  | write : Addr → Mem
  -- Read value from address
  | read : Addr → Mem

open Base in
open Tm in
open Ty in
def exmp1 : Tm Mem [] bool :=
  bnd (op (Mem.read 0) (cst false))
  (ife (var (Var.vq))
       (app (lam (var Var.vq)) (cst false))
       (op (Mem.write 1) (cst true)))

#reduce exmp1.stepn 10
-- =>         node (Mem.read 0) false
--                /            \
-- leaf (cst false)      node (Mem.write 1) true
--                         /           \
--           leaf (cst true)         leaf (cst false)

end TestBase

namespace Eff

-------------------- Effect Parameters

-- Effects are a pomonoid
-- * Binary operator, op
-- * Unit of op, unit
-- * Partial-order, leq
structure IsPoMonoid (α : Type u) where
  op : α → α → α
  op_assoc : ∀ {x y z}, op x (op y z) = op (op x y) z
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

structure PoMonoid : Type (u + 1) where
  carrier : Type u
  isPoMonoid : IsPoMonoid carrier

@[coe]
abbrev PoMonoid.toCarrier : PoMonoid.{u} → Type u :=
  PoMonoid.carrier

instance : CoeSort PoMonoid.{u} (Type u) where
  coe := PoMonoid.toCarrier

abbrev PoMonoid.op := fun (m : PoMonoid) => m.isPoMonoid.op
abbrev PoMonoid.unit := fun (m : PoMonoid) => m.isPoMonoid.unit
abbrev PoMonoid.leq := fun (m : PoMonoid) => m.isPoMonoid.leq

-- The effects our theory works over
-- Oper is the same as O above (set of operations)
-- eff is our assignment O to effects
structure Sig (E : PoMonoid.{0}) : Type 1 where
  oper : Type
  eff  : oper → E

-------------------- Syntax

inductive Ty (O : Sig E) : Type where
  | bool : Ty O
  | arr : Ty O → E → Ty O → Ty O

def Ctx (O : Sig E) : Type := List (Ty O)
def Ctx.ext {O : Sig E} : Ctx O → Ty O → Ctx O := fun Γ A => A :: Γ

inductive Var {O : Sig E} : Ctx O → Ty O → Type where
| vq {Γ : Ctx O} : Var (Γ.ext A) A
| vp {Γ : Ctx O} : Var Γ A → Var (Γ.ext B) A

inductive Tm (O : Sig E) : Ctx O → Ty O → E → Type where
  -- Γ, x : A, Δ ⊢ x : A ! 1
  | var : Var Γ A → Tm O Γ A E.unit
  -- Γ ⊢ t : e2
  | sub : E.leq e1 e2 → Tm O Γ A e1 → Tm O Γ A e2
  -- Γ ⊢ true : bool ! 1 and Γ ⊢ false : bool ! 1
  | cst : Bool → Tm O Γ Ty.bool E.unit
  -- Γ ⊢ if t then u else r : A ! e
  | ife : Tm O Γ Ty.bool e1 → Tm O Γ A e2 → Tm O Γ A e2 → Tm O Γ A (E.op e1 e2)
  -- Γ ⊢ lam (x : A). t : A => B
  | lam : Tm O (Γ.ext A) B e → Tm O Γ (Ty.arr A e B) E.unit
  -- Γ ⊢ t u : B
  | app : Tm O Γ (Ty.arr A e B) e' → Tm O Γ A E.unit → Tm O Γ B (E.op e' e)
  -- Γ ⊢ o t : bool
  | op  : (o : O.oper) → Tm O Γ Ty.bool e → Tm O Γ Ty.bool (E.op e (O.eff o))
  -- Γ ⊢ let x := t in u : B
  | bnd : Tm O Γ A e1 → Tm O (Γ.ext A) B e2 → Tm O Γ B (E.op e1 e2)

-------------------- Substitution

def Ren {O : Sig E} (Γ Δ : Ctx O): Type := ∀ {A}, Var Δ A → Var Γ A
def Ren.id : Ren Γ Γ := fun v => v
def Ren.p : Ren Γ Δ → Ren (Γ.ext A) (Δ.ext A) :=
  fun σ _ v => match v with | Var.vq => Var.vq | Var.vp x => Var.vp (σ x)
def Ren.wk : Ren (Γ.ext A) Γ := Var.vp

def Tm.rename : Tm O Δ A e → Ren Γ Δ → Tm O Γ A e
  | var v => fun σ => var (σ v)
  | cst b => fun _ => cst b
  | sub p t => fun σ => sub p (t.rename σ)
  | ife t u v => fun σ => ife (t.rename σ) (u.rename σ) (v.rename σ)
  | lam t => fun σ => lam (t.rename σ.p)
  | app t u => fun σ => app (t.rename σ) (u.rename σ)
  | op o t => fun σ => op o (t.rename σ)
  | bnd t u => fun σ => bnd (t.rename σ) (u.rename σ.p)

def Subst {O : Sig E} (Γ Δ : Ctx O) : Type := ∀ {A}, Var Δ A → Tm O Γ A E.unit

def Subst.id : Subst Γ Γ := Tm.var
def Subst.wk : Subst (Γ.ext A) Γ := Tm.var ∘ Var.vp
def Subst.p  : Subst Γ Δ → Subst (Γ.ext A) (Δ.ext A) :=
  fun σ _ v => match v with | Var.vq => Tm.var Var.vq | Var.vp x => (σ x).rename Ren.wk
def Subst.ext {O : Sig E} {Γ Δ : Ctx O} {A : Ty O} : Subst Γ Δ → Tm O Γ A E.unit → Subst Γ (Δ.ext A) :=
  fun σ t _ v => match v with | Var.vq => t | Var.vp x => σ x

def Tm.subst : Tm O Δ A e → Subst Γ Δ → Tm O Γ A e
  | var v => fun σ => σ v
  | cst b => fun _ => cst b
  | sub p t => fun σ => sub p (t.subst σ)
  | ife t u v => fun σ => ife (t.subst σ) (u.subst σ) (v.subst σ)
  | lam t => fun σ => lam (t.subst σ.p)
  | app t u => fun σ => app (t.subst σ) (u.subst σ)
  | op o t => fun σ => op o (t.subst σ)
  | bnd t u => fun σ => bnd (t.subst σ) (u.subst σ.p)

def Tm.beta {O : Sig E} {Γ : Ctx O} {A B : Ty O} : Tm O (Γ.ext A) B e → Tm O Γ A E.unit → Tm O Γ B e :=
  fun t u => t.subst (Subst.id.ext u)

-------------------- Free monad

inductive Free (O : Sig E) (P : E → Type) : E → Type where
  | leaf : P e → Free O P e
  | node : (o : O.oper) → Bool → Free O P e → Free O P e → Free O P (E.op (O.eff o) e)
  | weak : E.leq e1 e2 → Free O P e1 → Free O P e2

def Free.coe {O : Sig E} (h : E.leq e1 e2) : Free O P e1 → Free O P e2
  | leaf p => weak h (leaf p)
  | node o b l r => weak h (node o b l r)
  | weak h' t => weak (E.isPoMonoid.leq_trans h' h) t

def Free.subst {O : Sig E} (h : e1 = e2) : Free O P e1 → Free O P e2 :=
  fun f => f.coe (match h with | Eq.refl _ => E.isPoMonoid.leq_refl)

-- To avoid name clash with lean monads
def Free.ret {O : Sig E} {P : E → Type} : P e → Free O P e :=
  Free.leaf

-- To avoid name clash with lean monads
def Free.ext {O : Sig E} {P Q : E → Type}
  : Free O P e1 → (∀ {e'}, P e' → Free O Q (E.op e' e2)) → Free O Q (E.op e1 e2)
  | leaf a => fun f => f a
  -- Both cases have necessary coercion
  | node o b l r => fun f => (node o b (l.ext f) (r.ext f)).subst E.isPoMonoid.op_assoc
  | weak h t => fun f => weak (E.isPoMonoid.op_mono_left h) (t.ext f)

def Free.ext1 {O : Sig E} : Free O P e → (∀ {e'}, P e' → Free O Q e') → Free O Q e :=
  fun q f =>
   let x := Free.ext (e2 := E.unit) q (fun a => (f a).subst E.isPoMonoid.unit_right.symm);
   x.subst E.isPoMonoid.unit_right

def Free.run {O : Sig E} {Γ : Ctx O} : (o : O.oper) → Bool → Free O (Tm O Γ Ty.bool) (O.eff o) :=
  fun o b => (node o b (ret (Tm.cst true)) (ret (Tm.cst false))).subst E.isPoMonoid.unit_right

open Free in
-- We must assume h = [] because Lean termination checker is weak
-- We must change e to E.op unit e whenever a redex reduces
def Tm.step {O : Sig E} {Γ : Ctx O} {A : Ty O} (h : Γ = []) : Tm O Γ A e → Free O (Tm O Γ A) e
  | var v => match v with | Var.vq => nomatch h | Var.vp _ => nomatch h
  | cst b => ret (cst b)
  | sub p t => (ret t).coe p
  | ife (cst true) u _ => (ret u).subst E.isPoMonoid.unit_left.symm
  | ife (cst false) _ v => (ret v).subst E.isPoMonoid.unit_left.symm
  | ife t u v => ext (t.step h) (fun t' => ret (ife t' u v))
  | lam t => ret (lam t)
  | app (lam t) u => (ret (t.beta u)).subst E.isPoMonoid.unit_left.symm
  | app t u => ext (t.step h) (fun t' => ret (app t' u))
  | op o (cst b) => (Free.run o b).subst E.isPoMonoid.unit_left.symm
  | op o t => ext (t.step h) (fun t' => ret (op o t'))
  | bnd (cst b) u => (ret (u.beta (cst b))).subst E.isPoMonoid.unit_left.symm
  | bnd (lam t) u => (ret (u.beta (lam t))).subst E.isPoMonoid.unit_left.symm
  | bnd t u => ext (t.step h) (fun t' => ret (bnd t' u))

-- Multistep Iteration
def Tm.stepn : Nat → Tm O [] A e → Free O (Tm O [] A) e
  | 0   => fun t => Free.ret t
  | n+1 => fun t => Free.ext1 (t.stepn n) (fun t' => t'.step (Eq.refl _))

end Eff

section TestEff

def Lang : Type → Type := fun α => List α → Prop

inductive mul (P : Lang α) (Q : Lang α) : List α → Prop where
 | cstr : P ℓ1 → Q ℓ2 → mul P Q (ℓ1 ++ ℓ2)

theorem Lang.mul_assoc {x y z : Lang α} : mul x (mul y z) = mul (mul x y) z := by
  funext ℓ
  apply propext
  constructor
  · intro h
    cases h with
    | cstr hx h =>
      cases h with
      | cstr hy hz => rw [← List.append_assoc]; exact .cstr (.cstr hx hy) hz
  · intro h
    cases h with
    | cstr h hz =>
      cases h with
      | cstr hx hy => rw [List.append_assoc]; exact .cstr hx (.cstr hy hz)

theorem Lang.mul_nil_left {x : Lang α} : mul (Eq []) x = x := by
  funext ℓ
  apply propext
  constructor
  · intro h
    cases h with
    | cstr h1 h2 => cases h1; exact h2
  · intro h
    exact .cstr (ℓ1 := []) rfl h

theorem Lang.mul_nil_right {x : Lang α} : mul x (Eq []) = x := by
  funext ℓ
  apply propext
  constructor
  · intro h
    cases h with
    | cstr h1 h2 => cases h2; rw [List.append_nil]; exact h1
  · intro h
    have h' := mul.cstr (Q := Eq []) h rfl
    rwa [List.append_nil] at h'

theorem Lang.mul_mono_left {x y z : Lang α} (h : ∀ {ℓ}, x ℓ → y ℓ) :
    ∀ {ℓ}, mul x z ℓ → mul y z ℓ
  | _, .cstr hx hz => .cstr (h hx) hz

theorem Lang.mul_mono_right {x y z : Lang α} (h : ∀ {ℓ}, x ℓ → y ℓ) :
    ∀ {ℓ}, mul z x ℓ → mul z y ℓ
  | _, .cstr hz hx => .cstr hz (h hx)

-- Languages of traces, under concatenation and inclusion
def MemEffIsPoMonoid : Eff.IsPoMonoid (Lang Mem) :=
  { op := mul
  , op_assoc := Lang.mul_assoc
  , unit := (Eq [])
  , unit_left := Lang.mul_nil_left
  , unit_right := Lang.mul_nil_right
  , leq := fun P Q => ∀ {ℓ}, P ℓ → Q ℓ
  , leq_refl := by intro _ _ h; exact h
  , leq_anti  := by intro _ _ h1 h2; funext _; exact propext ⟨h1, h2⟩
  , leq_trans := by intro _ _ _ h1 h2 _ h; exact h2 (h1 h)
  , op_mono_left := Lang.mul_mono_left
  , op_mono_right := Lang.mul_mono_right
  }

def MemEff : Eff.PoMonoid :=
  { carrier := Lang Mem
  , isPoMonoid := MemEffIsPoMonoid
  }


def MemE : Eff.Sig MemEff := {
    oper := Mem
  , eff := fun e => Eq (e :: [])
  }

def join : MemEff → MemEff → MemEff :=
  fun P Q => fun ℓ => P ℓ ∨ Q ℓ

theorem join_lub1 e1 e2 : MemEff.leq e1 (join e1 e2) := by intro _ h; exact Or.inl h
theorem join_lub2 e1 e2 : MemEff.leq e2 (join e1 e2) := by intro _ h; exact Or.inr h

def read0 : MemE.oper := Mem.read 0
def write1 : MemE.oper := Mem.write 1

open Eff in open Tm in open Ty in
def exmp21 : Tm MemE [] bool (MemEff.op MemEff.unit (MemE.eff read0)) :=
  op read0 (cst false)

open Eff in open Tm in open Ty in
def exmp22 : Tm MemE (Ty.bool :: []) bool (MemEff.op MemEff.unit (MemE.eff write1)) :=
  op write1 (cst true)

open Eff in open Tm in open Ty in
def exmp22' {e : MemEff} : Tm MemE (Ty.bool :: []) bool (join e (MemEff.op MemEff.unit (MemE.eff write1))) :=
  sub (join_lub2 _ (MemEff.op MemEff.unit (MemE.eff write1))) exmp22

open Eff in open Tm in open Ty in
def exmp23 : Tm MemE (Ty.bool :: []) bool (MemEff.op MemEff.unit MemEff.unit) :=
  app (lam (var Var.vq)) (cst false)

open Eff in open Tm in open Ty in
def exmp23' {e : MemEff} : Tm MemE (Ty.bool :: []) bool (join (MemEff.op MemEff.unit MemEff.unit) e) :=
  sub (join_lub1 (MemEff.op MemEff.unit MemEff.unit) _) exmp23

open Eff in open Tm in open Ty in
def exmp3 : Tm MemE (Ctx.ext [] Ty.bool) bool (MemEff.op MemEff.unit (join (MemEff.op MemEff.unit MemEff.unit) (MemEff.op MemEff.unit (MemE.eff write1)))) :=
  ife (var (Var.vq))
     exmp23'
     exmp22'

open Eff in open Tm in open Ty in
def exmp4 : Tm MemE [] bool (MemEff.op (MemEff.op MemEff.unit (MemE.eff read0)) (MemEff.op MemEff.unit (join (MemEff.op MemEff.unit MemEff.unit) (MemEff.op MemEff.unit (MemE.eff write1))))) :=
  bnd exmp21 exmp3

#reduce exmp4.stepn 10
-- => (omitting the weak nodes)
--            node (Mem.read 0) false
--                /            \
-- leaf (cst false)      node (Mem.write 1) true
--                         /           \
--           leaf (cst true)         leaf (cst false)

end TestEff

