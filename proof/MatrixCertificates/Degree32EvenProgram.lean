module

public import MatrixCertificates.Degree32EvenChart
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

namespace MultiplicationBudget.Even32
open Polynomial Filter Topology
open scoped Matrix
set_option maxRecDepth 12000
noncomputable section

def weights (v : Vec) (i : Fin 17) : ℝ := origin i + v i
def output (v : Vec) : ℝ[X] := wire (fun i=>C (weights v i)) X (C 256)
def coord (p : ℝ[X]) (i : Fin 17) : ℝ := p.coeff i.val

theorem samples_eval (v : Vec) (i : Fin 17) : samples v i = (output v).eval (i.val : ℝ) := by
  have hw := wire_map (fun g : ScalarGerm=>g.f v) (fun _ _=>rfl) (fun _ _=>rfl)
    par (constant i.val) (constant 256)
  have he := wire_map (Polynomial.eval (i.val:ℝ)) (fun _ _=>eval_add) (fun _ _=>eval_mul)
    (fun k=>C (weights v k)) X (C 256)
  change (wire par (constant i.val) (constant 256)).f v = _
  rw [hw]
  change wire (weights v) (i.val:ℝ) 256 = _
  simpa only [output,Function.comp_def,eval_C,eval_X] using he.symm

theorem origin_output : output 0 = X^16 := by
  have hw (i : Fin 17) (k : ℤ) (hk : origin i = k) :
      C (weights 0 i) = (k : ℝ[X]) := by
    simp only [weights,Pi.zero_apply,add_zero,hk,map_intCast]
  have h256 : C (256 : ℝ) = (256 : ℝ[X]) := map_natCast C 256
  simp only [output,wire,h256,
    hw 0 (4) rfl,hw 1 (8) rfl,hw 2 (8) rfl,hw 3 (4) rfl,hw 4 (-32) rfl,
    hw 5 (-6) rfl,hw 6 (18) rfl,hw 7 (-296) rfl,hw 8 (464) rfl,hw 9 (-80) rfl,
    hw 10 (0) rfl,hw 11 (0) rfl,hw 12 (0) rfl,hw 13 (64) rfl,hw 14 (64) rfl,
    hw 15 (32) rfl,hw 16 (1) rfl]
  norm_num
  ring

theorem output_degree (v : Vec) : (output v).natDegree ≤ 16 := by
  dsimp only [output,wire]
  compute_degree!

private theorem useProduct {V : Space ℝ} {a b p : ℝ[X]} {n : ℕ}
    (ha : a ∈ V) (hb : b ∈ V)
    (after : ∀ W : Space ℝ, V ≤ W → a*b ∈ W → Computes W n p) :
    Computes V (n+1) p :=
  .gate ha hb (after _ le_sup_left (Submodule.mem_sup_right
    (Submodule.subset_span (Set.mem_singleton _))))

private theorem const_mem {W : Space ℝ} (h : (1 : ℝ[X]) ∈ W) (r : ℝ) : C r ∈ W := by
  simpa only [smul_eq_C_mul,mul_one] using W.smul_mem r h

private theorem cmul_mem {W : Space ℝ} (r : ℝ) {p : ℝ[X]} (h : p ∈ W) : C r * p ∈ W := by
  simpa only [smul_eq_C_mul] using W.smul_mem r h

local macro "avail" : tactic => `(tactic|
  repeat' first | assumption | apply Submodule.add_mem | apply cmul_mem | apply const_mem)

theorem chart_computes (v : Vec) : Computes (inputs ℝ) 5 (output v) := by
  let p (i : Fin 17) : ℝ[X] := C (weights v i)
  let a : ℝ[X] := X*X
  let c₀ := a*(a+p 3*X)
  let c := c₀+p 2*a+p 1*X+p 0
  let d₀ := (c+p 4*X)*(a+p 5*X+p 6)
  let d := d₀+p 7*a+p 8*X+p 9
  let b := p 10+p 11*X+p 12*a
  let e := p 13+p 14*X+p 15*a
  change Computes _ _ (p 16*(d*(c*(d+b)+e))+C 256)
  have one₀ : (1 : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  have x₀ : (X : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  apply useProduct x₀ x₀
  intro W1 i1 ha
  change a ∈ W1 at ha
  have one₁ := i1 one₀
  have x₁ := i1 x₀
  apply useProduct (a:=a) (b:=a+p 3*X) ha (by avail)
  intro W2 i2 hc₀
  change c₀ ∈ W2 at hc₀
  have one₂ := i2 one₁
  have x₂ := i2 x₁
  have ha₂ := i2 ha
  have hc : c ∈ W2 := by dsimp only [c]; avail
  apply useProduct (a:=c+p 4*X) (b:=a+p 5*X+p 6) (by avail) (by avail)
  intro W3 i3 hd₀
  change d₀ ∈ W3 at hd₀
  have one₃ := i3 one₂
  have x₃ := i3 x₂
  have ha₃ := i3 ha₂
  have hc₃ := i3 hc
  have hd : d ∈ W3 := by dsimp only [d]; avail
  have hb : b ∈ W3 := by dsimp only [b]; avail
  have he : e ∈ W3 := by dsimp only [e]; avail
  apply useProduct hc₃ (W3.add_mem hd hb)
  intro W4 i4 hcdb
  apply useProduct (i4 hd) (W4.add_mem hcdb (i4 he))
  intro W5 i5 held
  have one₅ := i5 (i4 one₃)
  exact .finish (by avail)

private def grid : Matrix (Fin 17) (Fin 17) ℝ := Matrix.vandermonde fun i=>(i.val:ℝ)

private theorem sample_linear (v : Vec) : grid *ᵥ coord (output v) = samples v := by
  funext i
  rw [samples_eval]
  have hd : (output v).natDegree < 17 := (output_degree v).trans_lt (by decide)
  rw [Polynomial.eval_eq_sum_range' hd _]
  change (∑ j : Fin 17, ((i.val:ℝ)^j.val)*(output v).coeff j.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ=>((i.val:ℝ)^j)*(output v).coeff j) 17]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm ..

private theorem vand_inj {n : ℕ} (t : Fin n → ℝ) (ht : Function.Injective t) :
    Function.Injective (Matrix.vandermonde t).mulVec := by
  apply Matrix.mulVec_injective_of_isUnit
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  exact Matrix.det_vandermonde_ne_zero_iff.mpr ht

private theorem grid_inj : Function.Injective grid.mulVec := by
  apply vand_inj
  intro i j h
  change (i.val:ℝ)=(j.val:ℝ) at h
  exact Fin.ext (by exact_mod_cast h)

theorem coefficients_open (hs : Set.range samples ∈ 𝓝 (samples 0)) :
    Set.range (fun v=>coord (output v)) ∈ 𝓝 (coord (X^16)) := by
  rw [← origin_output]
  have cont : Continuous grid.mulVec := grid.mulVecLin.continuous_of_finiteDimensional
  have pre : grid.mulVec ⁻¹' Set.range samples ∈ 𝓝 (coord (output 0)) := by
    apply cont.continuousAt.preimage_mem_nhds
    rwa [sample_linear]
  apply Filter.mem_of_superset pre
  intro y hy
  obtain ⟨v,hv⟩ := hy
  exact ⟨v,grid_inj ((sample_linear v).trans hv)⟩

end
end MultiplicationBudget.Even32
