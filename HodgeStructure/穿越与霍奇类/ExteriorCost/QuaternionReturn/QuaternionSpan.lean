import QuaternionPlane

noncomputable section

namespace QuaternionReturn

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

omit [AddCommGroup X] [Module ℂ X] in
theorem separate (S : Submodule ℂ Y) {f g : X → Y} {T : X → X}
    (ht : Function.Surjective T)
    (h : ∀ x, f x + g (T x) ∈ S ∧ f x - g (T x) ∈ S) :
    (∀ x, f x ∈ S) ∧ (∀ x, g x ∈ S) := by
  constructor
  · intro x
    have hh := S.smul_mem (1/2 : ℂ) (S.add_mem (h x).1 (h x).2)
    convert hh using 1
    module
  · intro x
    obtain ⟨y,rfl⟩ := ht x
    have hh := S.smul_mem (1/2 : ℂ) (S.sub_mem (h y).1 (h y).2)
    convert hh using 1
    module

def Seen (S : Submodule ℂ Y) (f : Plane →ₗ[ℂ] X →ₗ[ℂ] Y)
    (R P : Plane) (back : Bool) : Prop :=
  ∃ T : X → X, Function.Surjective T ∧ ∀ x,
    f (sumSheet R P back) x + f (diffSheet R P back) (T x) ∈ S ∧
    f (sumSheet R P back) x - f (diffSheet R P back) (T x) ∈ S

theorem both (S : Submodule ℂ Y) (f : Plane →ₗ[ℂ] X →ₗ[ℂ] Y)
    (R P : Plane) (back : Bool) (hr : R*R = -1) (h : Seen S f R P back) :
    ∀ x, f P x ∈ S ∧ f (R*P) x ∈ S := by
  obtain ⟨T,ht,hT⟩ := h
  have hs := separate S (f:=f (sumSheet R P back)) (g:=f (diffSheet R P back)) ht hT
  intro x
  obtain ⟨h₁,h₂⟩ := sheets R P hr back
  have hx := hs.1 x
  have hy := hs.2 x
  rw [h₁,map_add,LinearMap.add_apply] at hx
  rw [h₂] at hy
  have hz : f P x - f (R*P) x ∈ S := by
    cases back
    · simpa [map_sub] using S.neg_mem hy
    · simpa [map_sub] using hy
  have ha := S.smul_mem (1/2 : ℂ) (S.add_mem hx hz)
  have hb := S.smul_mem (1/2 : ℂ) (S.sub_mem hx hz)
  constructor
  · convert ha using 1
    module
  · convert hb using 1
    module

theorem cross_full (S : Submodule ℂ Y) (f : Plane →ₗ[ℂ] X →ₗ[ℂ] Y)
    (a b : Bool) (ha : Seen S f A 1 a) (hb : Seen S f B C b) :
    ∀ Z x, f Z x ∈ S := by
  intro Z x
  obtain ⟨ho,hm⟩ := both S f A 1 a A_sq ha x
  rw [mul_one] at hm
  obtain ⟨hc,hd⟩ := both S f B C b B_sq hb x
  have hn : f B x ∈ S := by
    have eq : B = A - (C+B*C) := by rw [C_add,sub_sub_cancel]
    rw [eq,map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply]
    exact S.sub_mem hm (S.add_mem hc hd)
  have hh : f (A*B) x ∈ S := by
    have eq : A*B = C - B*C + 1 := by rw [C_sub,sub_add_cancel]
    rw [eq,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply]
    exact S.add_mem (S.sub_mem hc hd) ho
  obtain ⟨u,v,w,z,rfl⟩ := decomp Z
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem u ho) (S.smul_mem v hm))
    (S.smul_mem w hn)) (S.smul_mem z hh)

def separateWeight (H : Y →ₗ[ℂ] Y) (x : Y) :=
  (1/3 : ℂ) • ((4 : ℂ) • H (H x) - H (H (H (H x))))

theorem isolate (S : Submodule ℂ Y) (H : Y →ₗ[ℂ] Y)
    (hs : ∀ u ∈ S, H u ∈ S) {a b c : Y}
    (ha : H (H a) = 0) (hb : H (H b) = b) (hc : H (H c) = (4:ℂ) • c)
    (h : a+b+c ∈ S) : b ∈ S := by
  have h₂ := hs _ (hs _ h)
  have h₄ := hs _ (hs _ h₂)
  have hmem : separateWeight H (a+b+c) ∈ S :=
    S.smul_mem _ (S.sub_mem (S.smul_mem (4:ℂ) h₂) h₄)
  have eq : separateWeight H (a+b+c) = b := by
    simp only [separateWeight,map_add,ha,hb,hc,map_smul,map_zero]
    module
  rwa [eq] at hmem

end QuaternionReturn
