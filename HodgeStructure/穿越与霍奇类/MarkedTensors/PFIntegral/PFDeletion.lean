import Mathlib.Algebra.Group.Hom.Instances

namespace PFLoc

/-- Four adjacent groups with exactness at the two middle terms. -/
structure Row (A B C D : Type) [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] where
  push : A →+ B
  restrict : B →+ C
  boundary : C →+ D
  exactB : ∀ b, restrict b = 0 ↔ ∃ a, push a = b
  exactC : ∀ c, boundary c = 0 ↔ ∃ b, restrict b = c

variable {A B C D A' B' C' D' : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D] [AddCommGroup A'] [AddCommGroup B']
  [AddCommGroup C'] [AddCommGroup D']

structure Compare (m : Row A B C D) (u : Row A' B' C' D') where
  left : A →+ A'
  upper : B →+ B'
  lower : C →+ C'
  right : D →+ D'
  push : ∀ a, upper (m.push a) = u.push (left a)
  restrict : ∀ b, lower (m.restrict b) = u.restrict (upper b)
  boundary : ∀ c, right (m.boundary c) = u.boundary (lower c)

variable {m : Row A B C D} {u : Row A' B' C' D'}

theorem finiteKernel (f : Compare m u)
    (surj : Function.Surjective f.left) (inj : Function.Injective f.right) (c : C) :
    f.lower c = 0 ↔ ∃ b, f.upper b = 0 ∧ m.restrict b = c := by
  constructor
  · intro hc
    have h0 : m.boundary c = 0 := by
      apply inj
      rw [f.boundary,hc,map_zero,map_zero]
    obtain ⟨b, hb⟩ := (m.exactC _).mp h0
    have h1 : u.restrict (f.upper b) = 0 := by
      rw [←f.restrict,hb,hc]
    obtain ⟨a', ha'⟩ := (u.exactB _).mp h1
    obtain ⟨a,ha⟩ := surj a'
    refine ⟨b-m.push a,?_,?_⟩
    · rw [map_sub,f.push,ha,ha',sub_self]
    · have k := (m.exactB _).mpr ⟨a,rfl⟩
      rw [map_sub,hb,k,sub_zero]
  · rintro ⟨b,hb,rfl⟩
    rw [f.restrict,hb,map_zero]

theorem finiteInjective (f : Compare m u)
    (surj : Function.Surjective f.left) (inj : Function.Injective f.right)
    (h : Function.Injective f.upper) : Function.Injective f.lower := by
  intro x y hxy
  have h0 : f.lower (x-y) = 0 := by rw [map_sub,hxy,sub_self]
  obtain ⟨b,hb,r⟩ := (finiteKernel f surj inj (x-y)).mp h0
  have be : b=0 := h (by rw [hb,map_zero])
  rw [be,map_zero] at r
  exact sub_eq_zero.mp r.symm

variable {T₁ T₂ : Type} [AddCommGroup T₁] [AddCommGroup T₂]

/-- Bockstein descent. Apply after taking filtered colimits of both rows. -/
theorem readoutKernel (f : Compare m u)
    (surj : Function.Surjective f.left) (inj : Function.Injective f.right)
    (β₁ : B →+ T₁) (β₂ : C →+ T₂) (ρ₁ : T₁ →+ B') (ρ₂ : T₂ →+ C')
    (r : T₁ →+ T₂) (b₁ : Function.Surjective β₁) (b₂ : Function.Surjective β₂)
    (fac₁ : ∀ b, ρ₁ (β₁ b) = f.upper b) (fac₂ : ∀ c, ρ₂ (β₂ c) = f.lower c)
    (comm : ∀ b, r (β₁ b) = β₂ (m.restrict b)) (x : T₂) :
    ρ₂ x = 0 ↔ ∃ y, ρ₁ y = 0 ∧ r y = x := by
  constructor
  · intro h
    obtain ⟨c,rfl⟩ := b₂ x
    rw [fac₂,finiteKernel f surj inj] at h
    obtain ⟨b,hb,rfl⟩ := h
    exact ⟨β₁ b,by rw [fac₁,hb],comm b⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨b,rfl⟩ := b₁ y
    rw [comm,fac₂,f.restrict,←fac₁,hy,map_zero]

theorem readoutInjective (f : Compare m u)
    (surj : Function.Surjective f.left) (inj : Function.Injective f.right)
    (β₁ : B →+ T₁) (β₂ : C →+ T₂) (ρ₁ : T₁ →+ B') (ρ₂ : T₂ →+ C')
    (r : T₁ →+ T₂) (b₁ : Function.Surjective β₁) (b₂ : Function.Surjective β₂)
    (fac₁ : ∀ b, ρ₁ (β₁ b) = f.upper b) (fac₂ : ∀ c, ρ₂ (β₂ c) = f.lower c)
    (comm : ∀ b, r (β₁ b) = β₂ (m.restrict b))
    (h : Function.Injective ρ₁) : Function.Injective ρ₂ := by
  intro x y hxy
  have h0 : ρ₂ (x-y) = 0 := by rw [map_sub,hxy,sub_self]
  obtain ⟨t,ht,he⟩ :=
    (readoutKernel f surj inj β₁ β₂ ρ₁ ρ₂ r b₁ b₂ fac₁ fac₂ comm _).mp h0
  have te : t=0 := h (by rw [ht,map_zero])
  rw [te,map_zero] at he
  exact sub_eq_zero.mp he.symm

end PFLoc
