module
import Flexsem.Context
import Flexsem.Algebra

/-!
# Category-graded monadic PCF with grade quantifiers and constraints

`TGrMonadicPCF` with universal and existential quantification over grades (`all`, `exi`)
and with equations between grades. A term of `assrt e1 e2 A` is a term of `A` under the
hypothesis `e1 = e2` (`assume`, `provide`); a term of `guard e1 e2 A` pairs a term of `A`
with a proof of `e1 = e2` (`ensure`, `given`).
-/

---------------------------------------- Param ----------------------------------------

structure Sig (m : PosCat.{0}) : Type 1 where
  oper : Type
  dom  : oper → m
  cod  : oper → m
  gr   : (o : oper) → m.hom (dom o) (cod o)

---------------------------------------- Syntax ----------------------------------------

inductive Ty (O : Sig m) : Type where
  | nat
  | arr (A B : Ty O)
  | mon {k1 k2} (e : m.hom k1 k2) (A : Ty O)

  | all {k1 k2} (A : m.hom k1 k2 → Ty O)
  | exi {k1 k2} (A : m.hom k1 k2 → Ty O)

  | assrt (e1 e2 : m.hom k1 k2) (B : Ty O)
  | guard (e1 e2 : m.hom k1 k2) (B : Ty O)

open Ty

inductive Tm (O : Sig m) : Ctx (Ty O) → (Ty O) → Type where
  | var : Var Γ A → Tm O Γ A
  | cst : Nat → Tm O Γ nat
  | suc : Tm O Γ nat → Tm O Γ nat
  | prd : Tm O Γ nat → Tm O Γ nat
  | ifz : Tm O Γ nat → Tm O Γ A → Tm O Γ A → Tm O Γ A
  | lam : Tm O (Γ.ext A) B → Tm O Γ (arr A B)
  | app : Tm O Γ (arr A B) → Tm O Γ A → Tm O Γ B
  | ret : Tm O Γ A → Tm O Γ (mon (m.ident k) A)
  | sub : {e1 e2 : m.hom k1 k2} → (m.hom k1 k2).leq e1 e2 → Tm O Γ (mon e1 A) → Tm O Γ (mon e2 A)
  | op  : (o : O.oper) → Tm O Γ nat → Tm O Γ (mon (O.gr o) nat)
  | bnd : Tm O Γ (mon e1 A) → Tm O (Γ.ext A) (mon e2 B) → Tm O Γ (mon (m.comp e1 e2) B)
  | fix : Tm O (Γ.ext (mon e A)) (mon e A) → Tm O Γ (mon e A)

  | gen : (∀ e, Tm O Γ (A e)) → Tm O Γ (all A)
  | inst : Tm O Γ (all A) → ∀ e, Tm O Γ (A e)
  | wit : ∀ e, Tm O Γ (A e) → Tm O Γ (exi A)
  | opn : Tm O Γ (exi A) → (∀ e, Tm O (Γ.ext (A e)) B) → Tm O Γ B

  | assume  : (e1 = e2 → Tm O Γ A) → Tm O Γ (assrt e1 e2 A)
  | provide : e1 = e2 → Tm O Γ (assrt e1 e2 A) → Tm O Γ A

  | ensure : e1 = e2 → Tm O Γ A → Tm O Γ (guard e1 e2 A)
  | given  : Tm O Γ (guard e1 e2 A) → (e1 = e2 → Tm O (Γ.ext A) B) → Tm O Γ B

instance {O : Sig m} : HasVar (Tm O) where
  inj := Tm.var

def Tm.rename : Tm O Δ A → Renaming Γ Δ → Tm O Γ A
  | var v => fun σ => var (σ v)
  | cst n => fun _ => cst n
  | suc t => fun σ => suc (t.rename σ)
  | prd t => fun σ => prd (t.rename σ)
  | ifz t u v => fun σ => ifz (t.rename σ) (u.rename σ) (v.rename σ)
  | lam t => fun σ => lam (t.rename σ.p)
  | app t u => fun σ => app (t.rename σ) (u.rename σ)
  | ret t => fun σ => ret (t.rename σ)
  | sub h t => fun σ => sub h (t.rename σ)
  | op o t => fun σ => op o (t.rename σ)
  | bnd t u => fun σ => bnd (t.rename σ) (u.rename σ.p)
  | fix t => fun σ => fix (t.rename σ.p)
  | gen f => fun σ => gen (fun x => (f x).rename σ)
  | inst t e => fun σ => inst (t.rename σ) e
  | wit e t => fun σ => wit e (t.rename σ)
  | opn t f => fun σ => opn (t.rename σ)  (fun x => (f x).rename σ.p)
  | assume f => fun σ => assume (fun x => (f x).rename σ)
  | provide h t => fun σ => provide h (t.rename σ)
  | ensure h t => fun σ => ensure h (t.rename σ)
  | given t f => fun σ => given (t.rename σ) (fun x => (f x).rename σ.p)


instance {O : Sig m} : Rename (Tm O) where
  rename := Tm.rename

def Tm.subst : Tm O Δ A → Substitution (Tm O) Γ Δ → Tm O Γ A
  | var v => fun σ => σ v
  | cst n => fun _ => cst n
  | suc t => fun σ => suc (t.subst σ)
  | prd t => fun σ => prd (t.subst σ)
  | ifz t u v => fun σ => ifz (t.subst σ) (u.subst σ) (v.subst σ)
  | lam t => fun σ => lam (t.subst (Substitution.p σ))
  | app t u => fun σ => app (t.subst σ) (u.subst σ)
  | ret t => fun σ => ret (t.subst σ)
  | sub h t => fun σ => sub h (t.subst σ)
  | op o t => fun σ => op o (t.subst σ)
  | bnd t u => fun σ => bnd (t.subst σ) (u.subst (Substitution.p σ))
  | fix t => fun σ => fix (t.subst (Substitution.p σ))
  | gen f => fun σ => gen (fun x => (f x).subst σ)
  | inst t e => fun σ => inst (t.subst σ) e
  | wit e t => fun σ => wit e (t.subst σ)
  | opn t f => fun σ => opn (t.subst σ)  (fun x => (f x).subst (Substitution.p σ))
  | assume f => fun σ => assume (fun x => (f x).subst σ)
  | provide h t => fun σ => provide h (t.subst σ)
  | ensure h t => fun σ => ensure h (t.subst σ)
  | given t f => fun σ => given (t.subst σ) (fun x => (f x).subst (Substitution.p σ))

instance {O : Sig m} : Subst (Tm O) where
  subst := Tm.subst

---------------------------------------- Semantics ----------------------------------------

inductive Freer (O : Sig m) (α : ∀ {k1 k2}, m.hom k1 k2 → Type) : ∀ {k1 k2}, m.hom k1 k2 → Type where
  | leaf : α e → Freer O α e
  | node : (o : O.oper) → {e : m.hom (O.cod o) k} → Nat → (Nat → Freer O α e) → Freer O α (m.comp (O.gr o) e)
  | weak : (m.hom k1 k2).leq e1 e2 → Freer O α e1 → Freer O α e2

def Freer.coe {O : Sig m} {e1 e2 : m.hom k1 k2} (h : e1 = e2) : Freer O α e1 → Freer O α e2 :=
  fun f => match h with | Eq.refl _ => f

def Freer.bind {O : Sig m} {e1 : m.hom k1 k2} {e2 : m.hom k2 k3} {α β} : Freer O α e1 → (∀ {k} {e : m.hom k k2}, α e → Freer O β (m.comp e e2)) → Freer O β (m.comp e1 e2)
  | leaf a => fun f => f a
  | node o v k => fun f => (node o v (fun b => (k b).bind f)).coe m.isPosCat.comp_assoc.symm
  | weak h q => fun f => weak (m.isPosCat.comp_mono_left h) (q.bind f)

def Freer.bind1 {O : Sig m} {α β} : Freer O α e1 → (∀ {k1 k2} {e : m.hom k1 k2}, α e → Freer O β e) → Freer O β e1 :=
  fun q f =>
   let x := Freer.bind (e2 := m.ident _) q (fun a => (f a).coe m.isPosCat.ident_right.symm);
   x.coe m.isPosCat.ident_right

abbrev Tm.Graded (O : Sig m) (Γ : Ctx (Ty O)) (A : Ty O): ∀ {k1 k2}, m.hom k1 k2 → Type :=
  fun e => Tm O Γ (mon e A)

@[reducible]
def Ty.denote (O : Sig m) (Γ : Ctx (Ty O)) : Ty O → Type
  | nat =>  Tm O Γ nat
  | arr A B => Tm O Γ (arr A B)
  | mon e A => Freer O (Tm.Graded O Γ A) e
  | all A => Tm O Γ (all A)
  | exi A => Tm O Γ (exi A)
  | assrt e1 e2 A => Tm O Γ (assrt e1 e2 A)
  | guard e1 e2 A => Tm O Γ (guard e1 e2 A)

def done : Tm O Γ A → A.denote O Γ :=
  fun t =>
    match A with
    | nat => t
    | arr _ _ => t
    | mon _ _ => Freer.leaf t
    | all _ => t
    | exi _ => t
    | assrt _ _ _ => t
    | Ty.guard _ _ _ => t

def Freer.run {O : Sig m} {Γ : Ctx (Ty O)} : (o : O.oper) → Nat → Freer O (Tm.Graded O Γ nat) (O.gr o) :=
  fun o n => (node o n (fun m => leaf (Tm.ret (Tm.cst m)))).coe m.isPosCat.ident_right

def Tm.step {O : Sig m} {Γ : Ctx (Ty O)} {A : Ty O} (h : Γ = []) : Tm O Γ A → A.denote O Γ
  | var i => match i with | Var.vq => nomatch h | Var.vp _ => nomatch h
  | cst n => done (cst n)
  | suc (cst n) => done (cst (n + 1))
  | suc t => done (suc (t.step h))
  | prd (cst n) => done (cst (n - 1))
  | prd t => done (prd (t.step h))
  | ifz (cst 0) u _ => done u
  | ifz (cst _) _ v => done v
  | ifz t u v       => done (ifz (t.step h) u v)
  | lam t => done (lam t)
  | app (lam t) u => done (Substitution.beta t u)
  | app t u => done (app (t.step h) u)
  | ret t => done (ret t)
  | sub h t => Freer.weak h (done t)
  | op o (cst n) => Freer.run o n
  | op o t => done (op o (t.step h))
  | bnd (ret t) u => (done (Substitution.beta u t)).coe m.isPosCat.ident_left.symm
  | bnd t u => Freer.bind (t.step h) (fun t' => done (bnd t' u))
  | fix t => done (Substitution.beta t (fix t))
  | gen f => done (gen f)
  | inst (gen f) e => done (f e)
  | inst t e => done (inst (t.step h) e)
  | wit e t => done (wit e t)
  | opn (wit e t) f => done (Substitution.beta (f e) t)
  | opn t f => done (opn (t.step h) f)
  | assume f => done (assume f)
  | provide h (assume f) => done (f h)
  | provide p t => done (provide p (t.step h))
  | ensure h t => done (ensure h t)
  | given (ensure h t) f => done (Substitution.beta (f h) t)
  | given t f => done (given (t.step h) f)


def Tm.stepn : Nat → Tm O [] A → A.denote O []
  | 0 => fun t => done t
  | n + 1 =>
    match A with
    | nat | arr _ _ | all _ | exi _ | assrt _ _ _ | Ty.guard _ _ _ => fun t => (t.stepn n).step (Eq.refl _)
    | mon _ _ => fun t => (stepn n t).bind1 (fun t => t.step (Eq.refl _))
