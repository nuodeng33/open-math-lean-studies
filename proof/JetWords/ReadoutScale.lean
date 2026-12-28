module
public import JetWords.PhysicalRoot
public import JetWords.Monomial56

@[expose] public section

/-! From local readouts at X^56 + X^3 to ordinary, centered polynomials.
    The two local sections remain explicit inputs to the transfer theorem. -/
namespace JetWords.LowPlane
open Polynomial MultiplicationBudget
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def Centered (p : ℝ[X]) :=
  p.natDegree ≤ 56 ∧ p.coeff 56 = 1 ∧ p.coeff 55 = 0

def higher (p : ℝ[X]) : Block := fun i => p.coeff (54-i.val)
def lowSize (p : ℝ[X]) : ℝ := size (p.coeff 5) (p.coeff 4) (p.coeff 3)

def localReadout (t u : Block → ℝ) :=
  ∀ p : ℝ[X], Centered p → (∀ i, |higher p i| ≤ radius) →
    p.coeff 3 = 1 + t (higher p) * p.coeff 4 + u (higher p) * p.coeff 5 →
    Computes (inputs ℝ) 8 p

structure LocalPair (t u t' u' : Block → ℝ) : Prop where
  pos : Positive t u
  neg : Negative t' u'
  first : localReadout t u
  second : localReadout t' u'

def normalized (p : ℝ[X]) (s : ℝ) : ℝ[X] :=
  (s^56)⁻¹ • p.comp (C s * X)

theorem normalized_coeff (p : ℝ[X]) {s : ℝ} (hs : s ≠ 0) {j : ℕ} (hj : j ≤ 56) :
    (normalized p s).coeff j = p.coeff j / s^(56-j) := by
  have e : s^56 = s^(56-j) * s^j := by rw [← pow_add,Nat.sub_add_cancel hj]
  simp only [normalized,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,comp_C_mul_X_coeff,e]
  field_simp

theorem centered_norm {p : ℝ[X]} (hp : Centered p) {s : ℝ} (hs : s ≠ 0) :
    Centered (normalized p s) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr ?_,?_,?_⟩
  · intro j hj
    rw [show normalized p s = (s^56)⁻¹ • p.comp (C s * X) from rfl]
    simp [coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt hj)]
  · rw [normalized_coeff p hs (by decide : 56 ≤ 56),hp.2.1]
    norm_num
  · rw [normalized_coeff p hs (by decide : 55 ≤ 56),hp.2.2,zero_div]

theorem readout_scale {p : ℝ[X]} {s : ℝ} (hs : s ≠ 0)
    (h : Computes (inputs ℝ) 8 (normalized p s)) : Computes (inputs ℝ) 8 p := by
  have q := (h.rescaleInput s⁻¹).scaleOutput (s^56)
  have e : s^56 • (normalized p s).comp (C s⁻¹ * X) = p := by
    ext i
    simp only [normalized,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,comp_C_mul_X_coeff,inv_pow]
    field_simp
  exact e ▸ q

theorem LocalPair.cover {t u t' u' : Block → ℝ} (pair : LocalPair t u t' u')
    {p : ℝ[X]} (hp : Centered p) (hr : 0 < lowSize p)
    (hy : Small (higher p) (lowSize p)) : Computes (inputs ℝ) 8 p := by
  obtain ⟨s,hs,hz,f,g,hfg,e⟩ := physical_root pair.pos pair.neg
    (A:=p.coeff 5) (B:=p.coeff 4) (C:=p.coeff 3) hr hy
  let q := normalized p s
  have eq : higher q = fun i => higher p i / s^weight i := by
    funext i
    have hi : 56 - (54 - i.val) = weight i := by unfold weight; omega
    rw [← hi]
    exact normalized_coeff p hs (by omega : 54 - i.val ≤ 56)
  have hlocal : localReadout f g := by
    rcases hfg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact pair.first
    · exact pair.second
  apply readout_scale (s:=s) hs
  apply hlocal q (centered_norm hp hs)
  · intro i
    rw [eq]
    exact hz i
  rw [eq]
  dsimp only [q]
  rw [normalized_coeff p hs (by decide : 3 ≤ 56),
      normalized_coeff p hs (by decide : 4 ≤ 56),
      normalized_coeff p hs (by decide : 5 ≤ 56)]
  norm_num only [Nat.reduceSub]
  field_simp
  linear_combination -e

theorem LocalPair.uniform_exterior {t u t' u' : Block → ℝ} (pair : LocalPair t u t' u')
    {M : ℝ} (hm : 0 ≤ M) {p : ℝ[X]} (hp : Centered p)
    (hy : ∀ j : ℕ, 6 ≤ j → j ≤ 54 → |p.coeff j| ≤ M)
    (ext : (64*(1+2^100*M))^52 < |p.coeff 4|) : Computes (inputs ℝ) 8 p := by
  have rb : 64*(1+2^100*M) < powerRoot (p.coeff 4) 52 := by
    by_contra! le
    have g := pow_le_pow_left₀ (show 0 ≤ powerRoot (p.coeff 4) 52 from
      Real.rpow_nonneg (abs_nonneg _) _) le 52
    rw [root_power _ _ (by decide)] at g
    exact ext.not_ge g
  have le : 64*(1+2^100*M) < lowSize p :=
    rb.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hpos : 0 ≤ 2^100*M := by positivity
  have large : 1+2^100*M ≤ lowSize p/64 := by linarith
  apply pair.cover hp (by linarith)
  intro i
  have h : |higher p i| ≤ M := hy (54-i.val) (by omega) (by omega)
  have hn : 1 ≤ lowSize p / 64 := by linarith
  have hpow := le_self_pow₀ hn (show weight i ≠ 0 by unfold weight; omega)
  refine h.trans ?_
  unfold radius
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  linarith

#print axioms normalized_coeff
#print axioms readout_scale
#print axioms LocalPair.cover
#print axioms LocalPair.uniform_exterior
end
end JetWords.LowPlane
