module

public import RankCompetition.TR05.JetPartition

/-!
A rank gain in the two-parameter family comes from a genuine partition with one additional block.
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

variable {i : I} {a c : ℕ}

omit [Fintype K] [Fintype Q] in
theorem factor_ray (A : Q → Finset K) (e : K) (he : ∀ l, e ∈ A l)
    (hq : b i = a+1+(c+1)) (v : ℝ) (hc : (a+1:ℝ)*v = c+1) (hv : v ≠ -1) :
    ∃ U W : ℝ[X], ∀ y : ℝ × Data b K, y.1 ≠ 0 →
      through (deform A b i) v y =
        output A (divided b i a c) (move e b i a c U W v y) := by
  obtain ⟨U,W,h⟩ := two_coefficients a c v hc hv
  refine ⟨U,W,?_⟩
  rintro ⟨s,x⟩ hs
  change s ≠ 0 at hs
  funext l
  simp only [through,ray,Prod.smul_mk,smul_eq_mul,mul_one,deform,output,total]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,Fintype.sum_option,Fintype.sum_option]
  have ht (j : {j // j ≠ i}) : terms b i (s*v,s) j = coeffs b j := by
    simp [terms,Ne.symm j.property]
  have hi : terms b i (s*v,s) i = extractAt (b i) (s*v) s := by simp [terms]
  simp only [ht,hi]
  simp only [coeffs,move,divided,lcoeff_apply,Nat.add_sub_cancel]
  rw [moved_item (he l),moved_item (he l)]
  have hl := h s hs (item (A l) (x i))
  have heq : extractAt (b i) (s*v) s = extractAt (a+1+(c+1)) (s*v) s := by rw [hq]
  simp only [shifted,heq]
  rw [mul_add] at hl
  rw [hl,add_assoc]

theorem split_step (A : Q → Finset K) (e : K) (he : ∀ l, e ∈ A l)
    {d : ℕ} (h : Raised A b d) :
    ∃ (i : I) (a c : ℕ), b i = a+1+(c+1) ∧ Attains A (divided b i a c) (d+1) := by
  obtain ⟨i,j,hj,s,hs,z,hz⟩ := h
  let a := j.val
  let c := b i - (a+2)
  let v := ratio (b i) j
  have hq : b i = a+1+(c+1) := by dsimp [a,c];omega
  have hφ : (a+1:ℝ)*v = c+1 := by simpa [a,v] using ratio_center j hq 1
  have hv : v ≠ -1 := ne_of_gt (lt_of_lt_of_le (by norm_num) (ratio_nonneg j))
  obtain ⟨U,W,hF⟩ := factor_ray A e he hq v hφ hv
  let g := move e b i a c U W v
  have hd := move_smooth e b i a c U W v (s,z) hs
  have hloc : through (deform A b i) v =ᶠ[𝓝 (s,z)] output A (divided b i a c) ∘ g := by
    filter_upwards [continuous_fst.continuousAt.eventually (isOpen_ne.mem_nhds hs)] with y hy
    exact hF _ hy
  have hp : PMap (output A (divided b i a c)) := fixed_poly _ _
  obtain hle := chain_range hloc (analytic_vector hp _).differentiableAt hd
  exact ⟨i,a,c,hq,g (s,z),(show d+1 ≤ _ from hz).trans (Submodule.finrank_mono hle)⟩

end RankCompetition.TR05.Jet
