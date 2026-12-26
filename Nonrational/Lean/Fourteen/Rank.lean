module

public import Fourteen.ThirteenSolution
public import Fourteen.ThirteenRepair
public import Fourteen.Repair
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen

/-! Ordinary rank on a prescribed zero and positive pattern. For a matrix
taking values in a real subfield we compute rank in the ambient real space. -/

namespace Support

open scoped Classical
variable {m n : ℕ}

abbrev Table (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

def Fits (B : Fin m → Fin n → Bool) (M : Table m n) : Prop :=
  ∀ f i, if B f i then M f i = 0 else 0 < M f i

def ranks (B : Fin m → Fin n → Bool) (K : Subfield ℝ) : Set ℕ :=
  {r | ∃ M : Table m n, (∀ f i, M f i ∈ K) ∧ Fits B M ∧ M.rank = r}

/-- A rank bound is equivalent to factorization by finitely many
real vectors and real linear forms of the same ambient dimension. -/
theorem factor {r : ℕ} {M : Table m n} (hr : M.rank ≤ r) :
    ∃ (p : Fin n → Fin r → ℝ) (L : Fin m → (Fin r → ℝ) →ₗ[ℝ] ℝ),
      ∀ f i, L f (p i) = M f i := by
  let V := Submodule.span ℝ (Set.range M.col)
  have hd : Module.finrank ℝ V ≤ r := (Matrix.finrank_span_range_col M).le.trans hr
  have hl : Module.finrank ℝ V ≤ Module.finrank ℝ (Fin r → ℝ) := by simpa using hd
  obtain ⟨a, ha⟩ := finrank_le_iff_exists_linearMap.mp hl
  obtain ⟨b, hb⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)
  let v (i) : V := ⟨M.col i, Submodule.subset_span (Set.mem_range_self i)⟩
  refine ⟨fun i ↦ a (v i), fun f ↦ (LinearMap.proj f).comp (V.subtype.comp b), ?_⟩
  intro f i
  have he : b (a (v i)) = v i := LinearMap.congr_fun hb (v i)
  simp only [LinearMap.comp_apply, he]
  rfl

theorem rank_le {r : ℕ} {M : Table m n} (p : Fin n → Fin r → ℝ)
    (L : Fin m → (Fin r → ℝ) →ₗ[ℝ] ℝ) (h : ∀ f i, L f (p i) = M f i) :
    M.rank ≤ r := by
  let g : (Fin r → ℝ) →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi L
  have hi : Submodule.span ℝ (Set.range M.col) ≤ g.range := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨p i, funext fun f ↦ h f i⟩
  rw [← Matrix.finrank_span_range_col]
  exact (Submodule.finrank_mono hi).trans (g.finrank_range_le.trans (by simp))

/-- A correction of one entry costs at most one additional dimension. -/
theorem repair_rank {M : Table m n} (p : Fin n → Vec) (L : Fin m → Form)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (h : ∀ f i, M f i = L f (p i) - a f * b i) :
    M.rank ≤ 6 := by
  let tail : (Fin 6 → ℝ) →ₗ[ℝ] Vec := LinearMap.funLeft ℝ ℝ Fin.succ
  let y : Fin n → Fin 6 → ℝ := fun i ↦ Fin.cons (b i) (p i)
  let g : Fin m → ((Fin 6 → ℝ) →ₗ[ℝ] ℝ) :=
    fun f ↦ (L f).comp tail - a f • (LinearMap.proj 0 : (Fin 6 → ℝ) →ₗ[ℝ] ℝ)
  apply rank_le y g
  intro f i
  have he : tail (y i) = p i := by
    funext j
    simp [tail, y]
  simp only [h, g, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    LinearMap.comp_apply, he, smul_eq_mul]
  simp [y]

variable {B : Fin m → Fin n → Bool}

/-- A finite certificate that extracts the five independent columns and
the seven incidences from an arbitrary real factorization of this pattern. -/
structure Extracts (B : Fin m → Fin n → Bool) where
  pts : Fin 14 → Fin n
  forms : Fin 20 → Fin m
  agree : ∀ f i, needed f i = true → B (forms f) (pts i) = onFace f i
  seven : ∀ (p : Fin n → Vec) (L : Fin m → Form),
    (∀ f i, if B f i then L f (p i) = 0 else 0 < L f (p i)) → Seven (p ∘ pts)

theorem Extracts.lower {M : Table m n} (e : Extracts B) (h : Fits B M) : 5 ≤ M.rank := by
  let V := Submodule.span ℝ (Set.range M.col)
  let v (i) : V := ⟨M.col i, Submodule.subset_span (Set.mem_range_self i)⟩
  let l (f : Fin m) : V →ₗ[ℝ] ℝ := (LinearMap.proj f).comp V.subtype
  have ha : Anchors (v ∘ e.pts) (l ∘ e.forms) := by
    intro f i ht
    rw [← e.agree f i ht]
    exact h _ _
  have hi := selected_independent ha
  rw [← Matrix.finrank_span_range_col]
  simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank

theorem Extracts.necessary (e : Extracts B) {K : Subfield ℝ} {M : Table m n}
    (hk : ∀ f i, M f i ∈ K) (h : Fits B M) (hr : M.rank ≤ 5) : Real.sqrt 5 ∈ K := by
  obtain ⟨p, L, he⟩ := factor hr
  have hp (f i) : if B f i then L f (p i) = 0 else 0 < L f (p i) := by
    simpa only [he] using h f i
  have ha : Anchors (p ∘ e.pts) (L ∘ e.forms) := by
    intro f i ht
    rw [← e.agree f i ht]
    exact hp _ _
  have hx : ratio (p ∘ e.pts) (L ∘ e.forms) ∈ K := by
    unfold ratio
    simp only [Function.comp_apply, he]
    exact K.div_mem (K.mul_mem (K.div_mem (hk _ _) (hk _ _)) (hk _ _)) (hk _ _)
  rw [← ha.forced_value (e.seven p L hp), two_mul]
  exact K.add_mem (K.add_mem hx hx) K.one_mem

/-- Least ordinary rank, with the field of the allowed entries specified. -/
theorem Extracts.exact_min (e : Extracts B) (K : Subfield ℝ)
    (h₅ : Real.sqrt 5 ∈ K → ∃ (p : Fin n → Vec) (L : Fin m → Form),
      (∀ f i, if B f i then L f (p i) = 0 else 0 < L f (p i)) ∧ ∀ f i, L f (p i) ∈ K)
    (h₆ : ∃ M : Table m n, (∀ f i, M f i ∈ K) ∧ Fits B M ∧ M.rank ≤ 6) :
    IsLeast (ranks B K) (if Real.sqrt 5 ∈ K then 5 else 6) := by
  classical
  split
  · next hK =>
      obtain ⟨p, L, hp, hk⟩ := h₅ hK
      let M : Table m n := Matrix.of (fun f i ↦ L f (p i))
      have hlo : 5 ≤ M.rank := e.lower (M := M) hp
      have hhi : M.rank ≤ 5 := rank_le p L (M := M) (fun _ _ ↦ rfl)
      refine ⟨⟨M, hk, hp, hhi.antisymm hlo⟩, ?_⟩
      rintro _ ⟨M', _, hf, rfl⟩
      exact e.lower hf
  · next hK =>
      have lower (M : Table m n) (hk : ∀ f i, M f i ∈ K) (hf : Fits B M) : 6 ≤ M.rank :=
        lt_of_not_ge (fun he ↦ hK (e.necessary hk hf he))
      obtain ⟨M, hk, hf, hhi⟩ := h₆
      refine ⟨⟨M, hk, hf, hhi.antisymm (lower M hk hf)⟩, ?_⟩
      rintro _ ⟨M', hk', hf', rfl⟩
      exact lower M' hk' hf'

end Support
end Fourteen
