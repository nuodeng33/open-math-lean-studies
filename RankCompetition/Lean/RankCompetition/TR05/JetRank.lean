module

public import RankCompetition.TR05.JetRay

/-!
Strict growth along a proper split of a collection of polynomial paths.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group
variable {I K Q : Type} [Fintype I] [Fintype K] [Fintype Q] [DecidableEq K]
    {b : I → ℕ}

def Attains (A : Q → Finset K) (b : I → ℕ) (d : ℕ) : Prop :=
  ∃ x, d ≤ finrank ℝ (tangentImage (output A b) x)

def Raised (A : Q → Finset K) (b : I → ℕ) (d : ℕ) : Prop :=
  ∃ (i : I) (j : Fin (b i)) (_ : j.val+1 < b i) (s : ℝ) (_ : s ≠ 0) (z : Data b K),
    d < finrank ℝ (tangentImage (through (deform A b i) (ratio (b i) j)) (s,z))

omit [DecidableEq K] in
theorem raised_at (A : Q → Finset K) {d : ℕ} {i : I} {j : Fin (b i)}
    (hj : j.val+1 < b i) (w : ℝ × Data b K)
    (hw : d < finrank ℝ (tangentImage (through (deform A b i) (ratio (b i) j)) w)) :
    Raised A b d := by
  obtain ⟨s,hs,z,hz⟩ := nonzero_time (through_poly A b i (ratio (b i) j)) w
  exact ⟨i,j,hj,s,hs,z,hw.trans_le hz⟩

/-- The existence of independent ordinary points rules out a simultaneous
failure of all centered two-root splittings below ordinary dimension. -/
theorem raise_rank (A : Q → Finset K) {d : ℕ} (hb : ∀ i, 0 < b i)
    (hb' : ∃ i, 2 ≤ b i) (hd : d < (∑ i, b i) * Fintype.card K)
    (h : Attains A b d) {y : Data b K} (hy : Function.Injective (frame b (marked A) y)) :
    Raised A b d := by
  let G := output A b
  have hp : PMap G := fixed_poly _ _
  have hh := gain (Z:=Data b K) (marked A) (marked_poly A)
    (α := fun i => ratio (b i)) (fun _ => ratio_inj _) hy
  obtain ⟨x,hx,hg⟩ := ((optimal hp).and hh).some
  let M := tangentImage G x
  by_cases hr : d < finrank ℝ M
  · obtain ⟨i,hi⟩ := hb'
    let j : Fin (b i) := ⟨0,hb i⟩
    exact raised_at A (j := j) (by dsimp [j];omega) (0,x)
      (hr.trans_le (Submodule.finrank_mono (central A x (hb i) _)))
  have hm : finrank ℝ M < (∑ i, b i) * finrank ℝ (K → ℝ) := by
    rw [finrank_pi]
    exact (le_of_not_gt hr).trans_lt hd
  have he (i : I) : center (deform A b i) x = M := by
    have e : (fun u => deform A b i (0,u)) = G :=
      funext fun u => deform_center A u i (hb i) 0
    rw [center,e]
  have ht (i : I) (j : Fin (b i)) (w : ℝ × Data b K) :
      (marked A (mark (baseAt b i) (ratio (b i) j) w)).range ≤
        tangentImage (through (deform A b i) (ratio (b i) j)) w :=
    capture_ray A w.2 i j w.1
  obtain ⟨i,j,hj⟩ := hg (deform A b) (baseAt b) x M
    (fun i => analytic_vector (deform_poly A b i) _)
    (fun i => analytic_vector (base_poly i) _)
    (fun _ => Eventually.of_forall fun _ => rfl)
    (fun i t => (deform_center A x i (hb i) t).trans (deform_center A x i (hb i) 0).symm)
    he (fun i j => Eventually.of_forall (ht i j)) hm
  obtain ⟨w,hw⟩ := hj.exists
  have hj' : j.val+1 < b i := by
    by_contra! hj'
    have hq : b i = j.val+1 := by omega
    have heq : ratio (b i) j = 0 := by
      unfold ratio
      rw [show (b i:ℝ) = j.val+1 by exact_mod_cast hq,div_self (by positivity),sub_self]
    rw [heq] at hw
    exact hw.not_ge ((Submodule.finrank_mono (zero_deform A b i (hb i) w)).trans (hx w.2))
  obtain ⟨v,hv⟩ := h
  exact raised_at A hj' w (lt_of_le_of_lt (hv.trans (hx v)) hw)

end RankCompetition.TR05.Jet
