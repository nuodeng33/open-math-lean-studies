import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The finite critical values of a pencil act one at a time.
This lemma uses an actual algebraically fixed real line for each difference.
It does not assume that the initial vector is real. -/
open Module Submodule
noncomputable section
namespace PencilFixed

variable {K : Type*} [Field K] {V W : Type*}
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {I : Type*} (F : Submodule K V) (π : V →ₗ[K] W) (J : V → V)

/-- The piece of odd weight has no nonzero real vector in the filtration. -/
def Separated : Prop := ∀ v ∈ F, π v = 0 → J v = v → v = 0

def LocalLine (T : V → V) : Prop :=
  ∃ l, π l = 0 ∧ J l = l ∧ ∀ v, ∃ c : K, T v - v = c • l

theorem one_loop (hs : Separated F π J) {T : V → V}
    (hT : LocalLine π J T) {v : V} (hv : v ∈ F) (hw : T v ∈ F) : T v = v := by
  obtain ⟨l,hp,hj,hl⟩ := hT
  obtain ⟨c,hc⟩ := hl v
  apply sub_eq_zero.mp
  rw [hc]
  by_cases h : c = 0
  · rw [h,zero_smul]
  have h' : c • l ∈ F := hc ▸ F.sub_mem hw hv
  have hm : l ∈ F := by
    simpa only [inv_smul_smul₀ h] using F.smul_mem c⁻¹ h'
  rw [hs l hm hp hj,smul_zero]

def around (T : I → V ≃ₗ[K] V) : List (I × Bool) → V → V
  | [],v => v
  | (i,false)::w,v => T i (around T w v)
  | (i,true)::w,v => (T i).symm (around T w v)

/-- A single pass in each positive generator already controls arbitrary words and reversals. -/
theorem all_loops (hs : Separated F π J) (T : I → V ≃ₗ[K] V)
    (hT : ∀ i, LocalLine π J (T i)) {v : V} (hv : v ∈ F) :
    (∀ i, T i v ∈ F) ↔ ∀ w, around T w v = v := by
  constructor
  · intro h w
    have hfix (i : I) := one_loop F π J hs (hT i) hv (h i)
    induction w with
    | nil => rfl
    | cons a w ih =>
      rcases a with ⟨i,_|_⟩
      · rw [around,ih,hfix]
      · rw [around,ih]
        exact (T i).symm_apply_eq.mpr (hfix i).symm
  · intro h i
    have hi : T i v = v := h [(i,false)]
    rw [hi]
    exact hv

end PencilFixed
end