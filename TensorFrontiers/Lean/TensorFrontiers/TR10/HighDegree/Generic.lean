module

public import TensorFrontiers.TR10.HighDegree.Orbit

/-! A failed row recurrence forces large cyclic column spaces on a dense open set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

variable {α ι : Type} [TopologicalSpace α]

/-- Every nonempty open set contains a relatively open patch of P. -/
def Generic (P : α → Prop) : Prop :=
  ∀ x : α, ∀ U : α → Prop, (∀ᶠ y in 𝓝 x, U y) →
    ∃ y, ∀ᶠ z in 𝓝 y, U z ∧ P z

theorem Generic.mono {P Q : α → Prop} (h : Generic P) (hle : ∀ x, P x → Q x) :
    Generic Q := by
  intro x U hu
  obtain ⟨y, hy⟩ := h x U hu
  exact ⟨y, hy.mono fun z hz => ⟨hz.1, hle z hz.2⟩⟩

theorem Generic.and {P Q : α → Prop} (h : Generic P) (k : Generic Q) :
    Generic (fun z => P z ∧ Q z) := by
  intro x U hu
  obtain ⟨y, hy⟩ := h x U hu
  obtain ⟨z, hz⟩ := k y _ hy
  exact ⟨z, hz.mono fun _ ht => ⟨ht.1.1, ht.1.2, ht.2⟩⟩

theorem generic_finite {P : ι → α → Prop} {s : Set ι} (hs : s.Finite)
    (hp : ∀ i ∈ s, Generic (P i)) : Generic (fun x => ∀ i ∈ s, P i x) := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    intro x U hu
    exact ⟨x, hu.mono fun _ ha => ⟨ha, by simp⟩⟩
  | @insert i s hi hs ih =>
    have h := hp i (by simp)
    have ht := ih fun j hj => hp j (by simp [hj])
    exact (h.and ht).mono fun z hz j hj =>
      (Set.mem_insert_iff.mp hj).elim (fun he => he.symm ▸ hz.1) (hz.2 j)

theorem generic_open {P : α → Prop} (hop : ∀ x, P x → ∀ᶠ y in 𝓝 x, P y)
    (hne : ∀ x, ¬ ∀ᶠ y in 𝓝 x, ¬ P y) : Generic P := by
  intro x U hu
  obtain ⟨y, hy, hp⟩ : ∃ y, (∀ᶠ z in 𝓝 y, U z) ∧ P y := by
    by_contra hh
    apply hne x
    exact (eventually_eventually_nhds.mpr hu).mono fun y hy hp => hh ⟨y, hy, hp⟩
  exact ⟨y, hy.and (hop _ hp)⟩

theorem local_total {m : Family d n r} {x : Config d n} {P : Plane r}
    (h : ∀ᶠ y in 𝓝 x, m y ∈ P) (y : Config d n) : m y ∈ P := by
  have aux (S : Finset (Fin d)) :
      ∀ᶠ z in 𝓝 x, ∀ w, Varies z w S → m w ∈ P := by
    induction S using Finset.induction_on with
    | empty =>
      filter_upwards [h] with z hz
      intro w hw
      have e : w = z := funext fun j => hw j (by simp)
      rwa [e]
    | @insert j S hj ih =>
      filter_upwards [eventually_eventually_nhds.mpr ih] with z hz
      intro w hw
      have ha : ∀ᶠ v in 𝓝 (z j), m.toLinearMap w j v ∈ P := by
        have hc : Continuous (fun v : Space n => Function.update z j v) :=
          continuous_const.update _ continuous_id
        have ht := hc.tendsto (z j)
        rw [Function.update_eq_self] at ht
        filter_upwards [ht.eventually hz] with v hv
        rw [MultilinearMap.toLinearMap_apply]
        apply hv
        intro l hl
        by_cases hlj : l = j
        · simp [hlj]
        rw [Function.update_of_ne hlj, Function.update_of_ne hlj]
        exact hw l (by simp [hlj, hl])
      have hb := linear_extend _ (z j) ha (w j)
      rwa [MultilinearMap.toLinearMap_apply, Function.update_eq_self] at hb
  exact (aux univ).self_of_nhds y fun j hj => False.elim (hj (mem_univ j))

theorem generically_nonzero {T : Tensor d n} (F : Frame T r) (B : Sq r) (hb : B ≠ 0) :
    Generic (fun x => B *ᵥ F.m x ≠ 0) := by
  have hc : Continuous fun x => B *ᵥ F.m x := continuous_const.matrix_mulVec (packet_cont F.E)
  apply generic_open (fun x hx => (hc.tendsto x).eventually_ne hx)
  intro x he
  have hh : ∀ᶠ y in 𝓝 x, F.m y ∈ LinearMap.ker B.mulVecLin :=
    he.mono fun _ hy => not_not.mp hy
  have hv : LinearMap.ker B.mulVecLin = ⊤ := by
    apply top_unique
    rw [← F.full]
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    exact local_total hh y
  apply hb
  apply Matrix.mulVec_injective
  funext v
  have hzero : v ∈ LinearMap.ker B.mulVecLin := by rw [hv]; trivial
  rw [zero_mulVec]
  exact hzero

def prior (l : Space r) (A B : Sq r) (q : ℕ) : Plane r :=
  Submodule.span ℂ (Set.range fun i : Fin q => l ᵥ* (A^i.val * B))

theorem prior_shift (l : Space r) (A B : Sq r) (q : ℕ) (c : ℂ)
    (h : l ᵥ* (A^(q+1)*B) ∉ prior l A B (q+1)) :
    l ᵥ* (A^q * ((A - c • (1 : Sq r)) * B)) ∉
      prior l A ((A - c • (1 : Sq r)) * B) q := by
  have he (k : ℕ) : l ᵥ* (A^k * ((A - c • (1 : Sq r)) * B)) =
      l ᵥ* (A^(k+1)*B) - c • (l ᵥ* (A^k*B)) := by
    rw [← Matrix.mul_assoc, mul_sub, Matrix.mul_smul, Matrix.mul_one, ← pow_succ,
      sub_mul, Matrix.smul_mul, Matrix.vecMul_sub, Matrix.vecMul_smul]
  let P := prior l A B (q+1)
  have hp (k : ℕ) (hk : k ≤ q) : l ᵥ* (A^k * B) ∈ P :=
    Submodule.subset_span ⟨(⟨k, Nat.lt_succ_iff.mpr hk⟩ : Fin (q+1)), rfl⟩
  have hle : prior l A ((A - c • (1 : Sq r)) * B) q ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change l ᵥ* (A^i.val * ((A - c • (1 : Sq r)) * B)) ∈ P
    rw [he]
    exact P.sub_mem (hp _ i.isLt) (P.smul_mem _ (hp _ i.isLt.le))
  intro hq
  have hh := hle hq
  rw [he] at hh
  have h' := P.add_mem hh (P.smul_mem c (hp _ le_rfl))
  rw [sub_add_cancel] at h'
  exact h h'

theorem generic_orbit {T : Tensor d n} (F : Frame T r) (l : Space r) (A : Sq r)
    (q : ℕ) (B : Sq r) (h : l ᵥ* (A^q * B) ∉ prior l A B q) :
    Generic (fun x => q < finrank ℂ (orbit A (B *ᵥ F.m x))) := by
  have hb : B ≠ 0 := by
    intro he
    apply h
    rw [he, mul_zero, vecMul_zero]
    exact Submodule.zero_mem _
  induction q generalizing B with
  | zero =>
    refine (generically_nonzero F B hb).mono ?_
    intro x hx
    exact lt_of_le_of_lt (Nat.zero_le _) (Submodule.finrank_lt_finrank_of_lt
      (show (⊥ : Plane r) < orbit A (B *ᵥ F.m x) from
        bot_lt_iff_ne_bot.mpr fun he => hx (he ▸ orbit_self A (B *ᵥ F.m x) :
          B *ᵥ F.m x ∈ (⊥ : Plane r))))
  | succ q ih =>
    let G (c : ℂ) (x : Config d n) :=
      q < finrank ℂ (orbit A (((A - c • (1 : Sq r)) * B) *ᵥ F.m x))
    have hg : Generic (fun x => ∀ c ∈ spectrum ℂ A.mulVecLin, G c x) := by
      apply generic_finite (P := G) (Module.End.finite_spectrum _)
      intro c _
      have hh := prior_shift l A B q c h
      apply ih _ hh
      intro he
      apply hh
      rw [he, mul_zero, vecMul_zero]
      exact Submodule.zero_mem _
    refine ((generically_nonzero F B hb).and hg).mono ?_
    intro x hx
    obtain ⟨c, hc, he⟩ := orbit_drop A (B *ᵥ F.m x) hx.1
    rw [mulVec_mulVec] at he
    exact lt_of_le_of_lt (hx.2 c hc) he

theorem generic_power {T : Tensor d n} (F : Frame T r) (l : Space r) (A : Sq r)
    (q : ℕ) (h : l ᵥ* A^q ∉ before l A q) :
    Generic (fun x => q < finrank ℂ (orbit A (F.m x))) := by
  have he := generic_orbit F l A q (1 : Sq r)
    (by simpa only [prior, before, Matrix.mul_one] using h)
  refine he.mono ?_
  intro x hx
  rwa [Matrix.one_mulVec] at hx

end TensorFrontiers.TR10.HighDegree
