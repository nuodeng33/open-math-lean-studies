module

public import RankCompetition.TR05.GrowthInduction

/-!
Rank increments for polynomial block families. Positive intersection
forces strictly smaller increments before saturation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group.Growth

variable {X D V : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup D] [Module ℝ D] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ D] [FiniteDimensional ℝ V]
variable (T : X → D →ₗ[ℝ] V) {n : ℕ}

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ D] in
theorem sections {P : X × D → Prop} (h : General P) :
    General (fun x => General (fun y => P (x,y))) := by
  obtain ⟨f,hf,⟨⟨x,y⟩,hy⟩,he⟩ := h
  exact ⟨_,hf.comp (PMap.id.prod (PMap.const y)),⟨x,hy⟩,fun a ha =>
    ⟨_,hf.comp ((PMap.const a).prod PMap.id),⟨y,ha⟩,fun _ ht => he _ ht⟩⟩

def total (n : ℕ) : ℕ := sSup (Set.range (fun x : Fin n → X => finrank ℝ (assemble T x).range))

omit [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [FiniteDimensional ℝ D]
    [FiniteDimensional ℝ V] in
theorem total_eq {x : Fin n → X} (h : Maximal (assemble T) x) :
    finrank ℝ (assemble T x).range = total T n :=
  (show IsGreatest (Set.range (fun y : Fin n → X => finrank ℝ (assemble T y).range))
    (finrank ℝ (assemble T x).range) from
      ⟨⟨x,rfl⟩,by rintro _ ⟨y,rfl⟩; exact h y⟩).csSup_eq.symm

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ D] in
theorem total_general (hp : ∀ u, PMap (fun x => T x u)) (n : ℕ) :
    General (fun x : Fin n → X => finrank ℝ (assemble T x).range = total T n) :=
  (maximal (assemble T) (poly_assemble hp)).mono fun _ hx => total_eq T hx

def prepend : X × (Fin n → X) →ₗ[ℝ] (Fin (n+1) → X) where
  toFun w := Fin.cons w.1 w.2
  map_add' a b := by ext j; cases j using Fin.cases <;> simp
  map_smul' a b := by ext j; cases j using Fin.cases <;> simp

omit [FiniteDimensional ℝ X] in
theorem prepend_surjective : Function.Surjective (prepend (X:=X) (n:=n)) := by
  intro x
  refine ⟨(x 0,fun j => x j.succ),?_⟩
  ext j; cases j using Fin.cases <;> simp [prepend]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ D] [FiniteDimensional ℝ V] in
theorem range_prepend (z : X) (x : Fin n → X) :
    (assemble T (prepend (z,x))).range = (T z).range ⊔ (assemble T x).range := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    rw [assemble_apply,Fin.sum_univ_succ]
    simp only [prepend,LinearMap.coe_mk,AddHom.coe_mk,Fin.cons_zero,Fin.cons_succ]
    apply Submodule.mem_sup.mpr
    exact ⟨_,LinearMap.mem_range_self (T z) (v 0),_,⟨fun j => v j.succ,rfl⟩,rfl⟩
  apply sup_le
  · rintro _ ⟨u,rfl⟩
    simpa [prepend] using block_mem T (prepend (z,x)) 0 u
  apply assemble_le
  exact fun i => ⟨i.succ,by simp [prepend]⟩

omit [FiniteDimensional ℝ D] in
theorem step_general (hp : ∀ u, PMap (fun x => T x u)) (n : ℕ) :
    General (fun z =>
      (total T n ≤ total T (n+1)) ∧
      total T (n+1) ≤ total T n + finrank ℝ (T z).range ∧
      Meets (T z).range T n (finrank ℝ (T z).range + total T n - total T (n+1))) := by
  have hc := (total_general T hp (n+1)).lift (PMap.linear prepend) prepend_surjective
  refine (sections hc).mono ?_
  intro z hz
  have hh := hz.and (total_general T hp n)
  obtain ⟨x,h₁,h₂⟩ := hh.some
  rw [range_prepend] at h₁
  have hm := Submodule.finrank_mono (le_sup_right :
    (assemble T x).range ≤ (T z).range ⊔ (assemble T x).range)
  have he := (T z).range.finrank_sup_add_finrank_inf_eq (assemble T x).range
  refine ⟨by omega,by omega,General.mono hh ?_⟩
  rintro y ⟨h₃,h₄⟩
  rw [range_prepend] at h₃
  have := (T z).range.finrank_sup_add_finrank_inf_eq (assemble T y).range
  omega

omit [FiniteDimensional ℝ D] in
theorem decline (hp : ∀ u, PMap (fun x => T x u)) {a : X} (ha : Function.Injective (T a))
    (hc : NoCommon T n)
    (hd : total T (n+1) < total T n + finrank ℝ D) :
    total T (n+2) - total T (n+1) < total T (n+1) - total T n := by
  have hl := lower T hp a
  obtain ⟨z,hz,⟨h₁,_,hs⟩,h₂,hu,ht⟩ :=
    (hl.and ((step_general T hp n).and (step_general T hp (n+1)))).some
  rw [LinearMap.finrank_range_of_inj ha] at hz
  by_contra! h
  have step {x y z c : ℕ} (h₁ : x ≤ y) (h₂ : y ≤ z) (h : y-x ≤ z-y) :
      c+y-z ≤ c+x-y := by omega
  have he := flat _ hc hs ht (step h₁ h₂ h)
  exact (Nat.ne_of_lt (show total T (n+1) < finrank ℝ (T z).range + total T n by omega))
    (by omega)

end RankCompetition.TR05.Group.Growth
