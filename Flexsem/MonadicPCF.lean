module
  import Flexsem.Context
  import Flexsem.GrMonad

inductive Ty : Type where
  | nat
  | arr (A B : Ty)
  | mon (A : Ty)

open Ty

inductive Tm (O : Type) : Ctx Ty → Ty → Type where
  | var : Var Γ A → Tm O Γ A
  | cst : Nat → Tm O Γ nat
  | suc : Tm O Γ nat → Tm O Γ nat
  | prd : Tm O Γ nat → Tm O Γ nat
  | ifz : Tm O Γ nat → Tm O Γ A → Tm O Γ A → Tm O Γ A
  | lam : Tm O (Γ.ext A) B → Tm O Γ (arr A B)
  | app : Tm O Γ (arr A B) → Tm O Γ A → Tm O Γ B
  | ret : Tm O Γ A → Tm O Γ (mon A)
  | op  : (o : O) → Tm O Γ nat → Tm O Γ (mon nat)
  | bnd : Tm O Γ (mon A) → Tm O (Γ.ext A) (mon B) → Tm O Γ (mon B)
  | fix : Tm O (Γ.ext (mon A)) (mon A) → Tm O Γ (mon A)

instance {O : Type} : HasVar (Tm O) where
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
  | op o t => fun σ => op o (t.rename σ)
  | bnd t u => fun σ => bnd (t.rename σ) (u.rename σ.p)
  | fix t => fun σ => fix (t.rename σ.p)

instance {O : Type} {A} : Rename (fun Γ => Tm O Γ A) where
  rename := Tm.rename

def substp : Substitution (Tm O) Γ Δ → Substitution (Tm O) (Γ.ext A) (Δ.ext A) :=
  fun σ _ v => match v with | Var.vq => HasVar.inj Var.vq | Var.vp x => (σ x).rename Renaming.weaken

def Tm.subst : Tm O Δ A → Substitution (Tm O) Γ Δ → Tm O Γ A
  | var v => fun σ => σ v
  | cst n => fun _ => cst n
  | suc t => fun σ => suc (t.subst σ)
  | prd t => fun σ => prd (t.subst σ)
  | ifz t u v => fun σ => ifz (t.subst σ) (u.subst σ) (v.subst σ)
  | lam t => fun σ => lam (t.subst (substp σ))
  | app t u => fun σ => app (t.subst σ) (u.subst σ)
  | ret t => fun σ => ret (t.subst σ)
  | op o t => fun σ => op o (t.subst σ)
  | bnd t u => fun σ => bnd (t.subst σ) (u.subst (substp σ))
  | fix t => fun σ => fix (t.subst (substp σ))

instance {O : Type} : Subst (Tm O) where
  subst := Tm.subst

inductive Freer (O : Type) : Type u → Type u where
  | leaf : α → Freer O α
  | node : O → Nat → (Nat → Freer O α) → Freer O α

def Freer.bind {α β} : Freer O α → (α → Freer O β) → Freer O β
  | leaf a => fun f => f a
  | node o n k => fun f => node o n (fun b => (k b).bind f)

instance {O : Type} : Monad (Freer O) where
  pure := Freer.leaf
  bind := Freer.bind

def Freer.run : O → Nat → Freer O (Tm O Γ (mon nat)) :=
  fun o n => node o n (fun m => leaf (Tm.ret (Tm.cst m)))

@[reducible]
def Ty.denote (O : Type) (Γ : Ctx Ty) : Ty → Type
  | nat => Tm O Γ nat
  | arr A B => Tm O Γ (arr A B)
  | mon A => Freer O (Tm O Γ (mon A))

def done : Tm O Γ A → A.denote O Γ :=
  fun t =>
    match A with
    | nat => t
    | arr _ _ => t
    | mon _ => Freer.leaf t

def run : A.denote O Γ → (Tm O Γ A → A.denote O Γ) → A.denote O Γ :=
  match A with
  | nat => fun t f => f t
  | arr _ _ => fun t f => f t
  | mon _ => fun t f => Freer.bind t f

def Tm.step {O : Type} (h : Γ = []) : Tm O Γ A → A.denote O Γ
  | var i => match i with | Var.vq => nomatch h | Var.vp _ => nomatch h
  | cst n => done (cst n)
  | suc t => done (suc (t.step h))
  | prd t => done (prd (t.step h))
  | ifz (cst 0) u _ => done u
  | ifz (cst _) _ v => done v
  | ifz t u v       => done (ifz (t.step h) u v)
  | lam t => done (lam t)
  | app (lam t) u => done (Substitution.beta t u)
  | app t u => done (app (t.step h) u)
  | ret t => done (ret t)
  | op o (cst n) => Freer.run o n
  | op o t => done (op o (t.step h))
  | bnd (ret t) u => done (Substitution.beta u t)
  | bnd t u => Freer.bind (t.step h) (fun t' => done (bnd t' u))
  | fix t => done (Substitution.beta t (fix t))

def Tm.stepn {O : Type} : Nat → Tm O [] A → A.denote O []
  | 0 => fun t => done t
  | n + 1 => fun t => run (t.stepn n) (fun t' => t'.step (Eq.refl _))

