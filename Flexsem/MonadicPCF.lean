module
import Flexsem.Context

/-!
# Monadic PCF

PCF with a monad type `mon A` and operations `op o : nat → mon nat` from a signature.
`Tm.step` is the small-step semantics of closed terms. At a type `mon A` the reduct is a
tree in the free monad `Freer O`, whose nodes are operation calls and whose leaves are
terms; at other types it is a term. `Tm.stepn` iterates it.
-/

---------------------------------------- Param ----------------------------------------

structure Sig : Type 1 where
  oper : Type

---------------------------------------- Syntax ----------------------------------------

inductive Ty : Type where
  | nat
  | arr (A B : Ty)
  | mon (A : Ty)

open Ty

inductive Tm (O : Sig) : Ctx Ty → Ty → Type where
  | var : Var Γ A → Tm O Γ A
  | cst : Nat → Tm O Γ nat
  | suc : Tm O Γ nat → Tm O Γ nat
  | prd : Tm O Γ nat → Tm O Γ nat
  | ifz : Tm O Γ nat → Tm O Γ A → Tm O Γ A → Tm O Γ A
  | lam : Tm O (Γ.ext A) B → Tm O Γ (arr A B)
  | app : Tm O Γ (arr A B) → Tm O Γ A → Tm O Γ B
  | ret : Tm O Γ A → Tm O Γ (mon A)
  | op  : (o : O.oper) → Tm O Γ nat → Tm O Γ (mon nat)
  | bnd : Tm O Γ (mon A) → Tm O (Γ.ext A) (mon B) → Tm O Γ (mon B)
  | fix : Tm O (Γ.ext (mon A)) (mon A) → Tm O Γ (mon A)

instance {O : Sig} : HasVar (Tm O) where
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

instance {O : Sig} : Rename (Tm O) where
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
  | op o t => fun σ => op o (t.subst σ)
  | bnd t u => fun σ => bnd (t.subst σ) (u.subst (Substitution.p σ))
  | fix t => fun σ => fix (t.subst (Substitution.p σ))

instance {O : Sig} : Subst (Tm O) where
  subst := Tm.subst

---------------------------------------- Semantics ----------------------------------------

inductive Freer (O : Sig) : Type → Type where
  | leaf : α → Freer O α
  | node : (o : O.oper) → Nat → (Nat → Freer O α) → Freer O α

def Freer.bind {α β} : Freer O α → (α → Freer O β) → Freer O β
  | leaf a => fun f => f a
  | node o v k => fun f => node o v (fun b => (k b).bind f)

instance {O : Sig} : Monad (Freer O) where
  pure := Freer.leaf
  bind := Freer.bind

@[reducible]
def Ty.denote (O : Sig) (Γ : Ctx Ty) : Ty → Type _
  | nat =>  Tm O Γ nat
  | arr A B => Tm O Γ (arr A B)
  | mon A => Freer O (Tm O Γ (mon A))

def done : Tm O Γ A → A.denote O Γ :=
  fun t =>
    match A with
    | nat => t
    | arr _ _ => t
    | mon _ => Freer.leaf t

def Freer.run : (o : O.oper) → Nat → Freer O (Tm O Γ (mon nat)) :=
  fun o n => node o n (fun m => leaf (Tm.ret (Tm.cst m)))

def Tm.step (h : Γ = []) : Tm O Γ A → A.denote O Γ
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
  | op o (cst n) => Freer.run o n
  | op o t => done (op o (t.step h))
  | bnd (ret t) u => done (Substitution.beta u t)
  | bnd t u => Freer.bind (t.step h) (fun t' => done (bnd t' u))
  | fix t => done (Substitution.beta t (fix t))

def dbind : A.denote O Γ → (Tm O Γ A → A.denote O Γ) → A.denote O Γ :=
  match A with
  | nat => fun t f => f t
  | arr _ _ => fun t f => f t
  | mon _ => fun t f => Freer.bind t f

def Tm.stepn : Nat → Tm O [] A → A.denote O []
  | 0 => fun t => done t
  | n + 1 => fun t => dbind (t.stepn n) (fun t' => t'.step (Eq.refl _))

