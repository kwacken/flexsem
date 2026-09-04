
module

@[expose]
public def Ctx (α : Type u) : Type u := List α
@[expose]
public def Ctx.ext {α : Type u} : Ctx α → α → Ctx α :=
  fun Γ A => A :: Γ

public inductive Var {α : Type u} : Ctx α → α → Type u where
  | vq {Γ : Ctx α} : Var (Γ.ext A) A
  | vp {Γ : Ctx α} : Var Γ A → Var (Γ.ext B) A

@[expose]
public def Renaming {α} (Γ Δ : Ctx α): Type u := ∀ {A}, Var Δ A → Var Γ A

public def Renaming.id {α} {Γ : Ctx α} : Renaming Γ Γ :=
  fun v => v

public def Renaming.p {α} {Γ Δ : Ctx α} {A : α}: Renaming Γ Δ → Renaming (Γ.ext A) (Δ.ext A) :=
  fun σ _ v => match v with | Var.vq => Var.vq | Var.vp x => Var.vp (σ x)

public def Renaming.weaken {α} {Γ : Ctx α} {A : α}: Renaming (Γ.ext A) Γ :=
  Var.vp

public class Rename {α : Type u} (Tm : Ctx α → Type v) : Type _ where
  rename : {Γ Δ : Ctx α} → Tm Δ → Renaming Γ Δ → Tm Γ

@[expose]
public def Substitution {α : Type u} (Tm : Ctx α → α → Type v) (Γ Δ : Ctx α): Type _ := ∀ {A}, Var Δ A → Tm Γ A

public class HasVar {α : Type u} (Tm : Ctx α → α → Type v) : Type _ where
  inj {Γ : Ctx α} {A : α} : Var Γ A → Tm Γ A

public class Subst {α : Type u} (Tm : Ctx α → α → Type v) : Type _ extends HasVar Tm where
  subst {Γ Δ : Ctx α} : {A : α} → Tm Δ A → Substitution Tm Γ Δ → Tm Γ A

public def Renaming.toSubst [HasVar Tm] : Renaming Γ Δ → Substitution Tm Γ Δ :=
  fun σ _ v => HasVar.inj (σ v)

public instance [Subst Tm] {A} : Rename (fun Γ => Tm Γ A) where
  rename := fun t σ => Subst.subst t (σ.toSubst)

public def Substitution.id [HasVar Tm] : Substitution Tm Γ Γ :=
  Renaming.id.toSubst

public def Substitution.weaken [HasVar Tm]: Substitution Tm (Γ.ext A) Γ :=
  Renaming.weaken.toSubst

public def Substitution.p [Subst Tm]: Substitution Tm Γ Δ → Substitution Tm (Γ.ext A) (Δ.ext A) :=
  fun σ _ v => match v with | Var.vq => HasVar.inj Var.vq | Var.vp x => Subst.subst (σ x) Substitution.weaken

public def Substitution.ext : Substitution Tm Γ Δ → Tm Γ A → Substitution Tm Γ (Δ.ext A) :=
  fun σ t _ v => match v with | Var.vq => t | Var.vp x => σ x

public def Substitution.beta [Subst Tm] : Tm (Γ.ext A) B → Tm Γ A → Tm Γ B :=
  fun t u => Subst.subst t (Substitution.id.ext u)
