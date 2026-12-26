module

public import TensorFrontiers.TR10.Cubic.Local.Split

/-! Normalize the coordinate rows independently, before comparing the different scales. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology Matrix
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Local


open scoped Matrix

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]
  {σ : Place R} {T : Cube ι} {p : κ → ι → ℂ} {c : κ → ℂ}
  {i : ι} {x : κ → R} {A : κ → ℂ}

def IsRow (s : Run σ T p c) (u : ι → ℂ) (x : κ → R) : Prop :=
  ∃ v : ι → R, σ.res ∘ v = u ∧ x = s.P *ᵥ v

variable {s : Run σ T p c}

theorem IsRow.red {u : ι → ℂ} (h : IsRow s u x) (t : κ) : σ.res (x t) = p t ⬝ᵥ u := by
  obtain ⟨v,hv,rfl⟩ := h
  rw [RingHom.map_mulVec,hv]
  simp [Matrix.mulVec,dotProduct,s.redP]

theorem IsRow.eval {u v w : ι → ℂ} {x y z : κ → R} (hx : IsRow s u x)
    (hy : IsRow s v y) (hz : IsRow s w z) :
    ∃ a, form s.w x y z = s.ε * a ∧ σ.res a = contract T u v w := by
  obtain ⟨l,hl,rfl⟩ := hx
  obtain ⟨m,hm,rfl⟩ := hy
  obtain ⟨n,hn,rfl⟩ := hz
  simpa only [hl,hm,hn] using s.eval l m n

theorem IsRow.dvd {u v w : ι → ℂ} {x y z : κ → R} (hx : IsRow s u x)
    (hy : IsRow s v y) (hz : IsRow s w z) : s.ε ∣ form s.w x y z := by
  obtain ⟨a,h,_⟩ := hx.eval hy hz
  exact ⟨a,h⟩

theorem constant_row (s : Run σ T p c) (u : ι → ℂ) : IsRow s u (s.P *ᵥ (σ.lift ∘ u)) :=
  ⟨_,by ext; simp,rfl⟩

variable [DecidableEq ι]

abbrev At (s : Run σ T p c) (i : ι) := IsRow s (Pi.single i 1)

theorem at_red (h : At s i x) (t : κ) : σ.res (x t) = p t i := by
  rw [h.red, dotProduct_single_one]

theorem at_eval {j k : ι} {y z : κ → R} (hi : At s i x) (hj : At s j y) (hk : At s k z) :
    ∃ a, form s.w x y z = s.ε * a ∧ σ.res a = T i j k := by
  simpa [contract,Pi.single_apply] using hi.eval hj hk

variable [DecidableEq κ]

/-- A normalized coordinate kills the ordinary directions of the fixed
outside evaluation. Dividing it by a common factor keeps this property. -/
structure Center (s : Run σ T p c) (C : Chart p c i A) where
  f : κ → R
  row : At s i f
  detect : ∀ (r : R), r ≠ 0 → ∀ y : κ → R, (∀ t ∉ C.S, f t = r * y t) →
    (∀ u v : ι → ℂ, (∀ t ∈ C.S, p t ⬝ᵥ u = 0) → (∀ t ∈ C.S, p t ⬝ᵥ v = 0) →
      (∑ t ∈ C.Sᶜ, c t * σ.res (y t) * (p t ⬝ᵥ u) * (p t ⬝ᵥ v)) = 0) →
    ∃ b : ℂ, ∀ t ∉ C.S, σ.res (y t) = b * A t

theorem center_exists [IsDomain R] (s : Run σ T p c) (C : Chart p c i A) :
    Nonempty (Center s C) := by
  let S := C.Sᶜ
  let P := block s.P S Finset.univ
  let v : ι → R := Pi.single i 1
  have hv : σ.res ∘ v = Pi.single i 1 := by
    funext j
    by_cases h : j = i <;> simp [v,h]
  have hP (t : κ) (u : ι → R) : (P *ᵥ u) t = if t ∈ S then (s.P *ᵥ u) t else 0 := by
    by_cases h : t ∈ S <;> simp [P,block,mulVec,dotProduct,h]
  obtain ⟨L,hL,hker⟩ := choose_gauge (P.map σ.res) (cut S A)
  have h0 : σ.res ∘ (P *ᵥ v) = 0 := by
    funext t
    simp only [Function.comp_apply,hP,Pi.zero_apply]
    split
    next ht =>
      have ht' : t ∉ C.S := Finset.mem_compl.mp ht
      rw [RingHom.map_mulVec,hv,mulVec_single_one]
      change σ.res (s.P t i) = 0
      rw [s.redP]
      exact not_ne_iff.mp (mt (C.support t).mpr ht')
    exact map_zero _
  obtain ⟨z,hz,he⟩ := project σ P L hL (P *ᵥ v) (by rw [h0,mulVec_zero])
  rw [← Matrix.mulVec_sub] at he
  refine ⟨s.P *ᵥ (v-z), ⟨v-z,?_,rfl⟩,?_⟩
  · funext j
    rw [Function.comp_apply, Pi.sub_apply, map_sub,show σ.res (z j) = 0 from congrFun hz j,
      sub_zero]
    exact congrFun hv j
  intro r hr y hy hk
  have hxy : P *ᵥ (v - z) = r • cut S y := by
    funext t
    by_cases ht : t ∈ S
    · rw [hP,ite_eq_left ht,hy t (Finset.mem_compl.mp ht),Pi.smul_apply,smul_eq_mul,cut,
        ite_eq_left ht]
    simp [hP, ht, cut]
  rw [hxy, mulVec_smul] at he
  have hl := (smul_eq_zero.mp he).resolve_left hr
  have hres : L *ᵥ cut S (σ.res ∘ y) = 0 := by
    have hh := res_mulVec σ (L.map σ.lift) (cut S y)
    rw [hl,lift_matrix,cut_res] at hh
    simpa using hh.symm
  obtain ⟨b,u,hu⟩ := C.kernel (σ.res ∘ y) hk
  have hproj : cut S (σ.res ∘ y) = b • cut S A + P.map σ.res *ᵥ u := by
    unfold P
    rw [res_block,block_eval]
    funext t
    by_cases ht : t ∈ S
    · have hg := hu t (Finset.mem_compl.mp ht)
      change σ.res (y t) = _ at hg
      simp [ht,cut,rows,hg,dotProduct,s.redP,mul_comm]
    simp [cut,ht]
  obtain ⟨a,ha⟩ := hker _ _ _ hproj hres
  refine ⟨a,fun t ht => ?_⟩
  have hts : t ∈ S := Finset.mem_compl.mpr ht
  simpa [cut,hts] using congrFun ha t

end TensorFrontiers.TR10.Cubic.Local
