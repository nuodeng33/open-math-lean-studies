module

public import TensorFrontiers.TR10.Cubic.Basic

/-! Cubic approximations from finitely many coefficient identities. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Upper

abbrev Jet := Fin 4 → ℂ

def pack (a b c d : ℂ) : Jet := ![a,b,c,d]

def val (x : Jet) (t : ℂ) : ℂ := x 0 + t * x 1 + t^2 * x 2 + t^3 * x 3

def convolution (x y : Jet) : Jet := pack
  (x 0 * y 0)
  (x 0 * y 1 + x 1 * y 0)
  (x 0 * y 2 + x 1 * y 1 + x 2 * y 0)
  (x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0)

def prod3 (x y z : Jet) : Jet := convolution (convolution x y) z

private def tail (x y : Jet) (t : ℂ) : ℂ :=
  x 1 * y 3 + x 2 * y 2 + x 3 * y 1 +
  t * (x 2 * y 3 + x 3 * y 2 + t * x 3 * y 3)

private lemma expand (x y : Jet) (t : ℂ) :
    val x t * val y t = val (convolution x y) t + t^4 * tail x y t := by
  simp [val, convolution, pack, tail]
  ring

private def remainder (x y z : Jet) (t : ℂ) : ℂ :=
  tail (convolution x y) z t + tail x y t * val z t

private lemma expand3 (x y z : Jet) (t : ℂ) :
    val x t * val y t * val z t =
    val (prod3 x y z) t + t^4 * remainder x y z t := by
  rw [expand, add_mul, expand]
  unfold prod3 remainder
  ring

private lemma cont_rem (x y z : Jet) : Continuous (remainder x y z) := by
  unfold remainder tail val
  fun_prop

variable {ι κ : Type} [Fintype κ] {n : ℕ}

def weighted (c : κ → ℂ) (X Y Z : κ → ι → Jet) (i j k : ι) : Jet :=
  ∑ u, c u • prod3 (X u i) (Y u j) (Z u k)

private lemma val_sum (t : ℂ) (c : κ → ℂ) (U : κ → Jet) :
    val (∑ u, c u • U u) t = ∑ u, c u * val (U u) t := by
  simp only [val, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_add, Finset.sum_add_distrib]
  simp only [mul_left_comm t, mul_left_comm (t^2), mul_left_comm (t^3)]

private lemma cubic_range (e : Fin n ≃ ι) (c : κ → ℂ)
    (x y z : κ → ι → ℂ) :
    encode e (tri c x y z) ∈ Set.range (cp (d := 3) (n := n) (r := Fintype.card κ)) := by
  let h := (Fintype.equivFin κ).symm
  let a (u : κ) : Fin 3 → Fin n → ℂ :=
    ![fun i => c u * x u (e i), fun j => y u (e j), fun k => z u (e k)]
  refine ⟨fun b => a (h b), ?_⟩
  funext w
  unfold cp
  rw [h.sum_comp (fun u => ∏ i, a u i (w i))]
  simp [a, encode, tri, Fin.prod_univ_three]

/-- No bound on the coefficients of individual rank-one terms is needed. -/
theorem border_of_jets (e : Fin n ≃ ι) (c : κ → ℂ)
    (X Y Z : κ → ι → Jet) (T : Cube ι)
    (h : ∀ i j k, weighted c X Y Z i j k = pack 0 0 0 (T i j k)) :
    Border (encode e T) (Fintype.card κ) := by
  let R (w : Word 3 n) (t : ℂ) := ∑ u, c u *
    remainder (X u (e (w 0))) (Y u (e (w 1))) (Z u (e (w 2))) t
  let g (t : ℂ) (w : Word 3 n) := encode e T w + t * R w t
  have hc (w : Word 3 n) : Continuous (R w) := by
    exact continuous_finsetSum _ fun _ _ => continuous_const.mul (cont_rem ..)
  have hg : Tendsto g (𝓝[≠] (0 : ℂ)) (𝓝 (encode e T)) := by
    apply tendsto_pi_nhds.mpr
    intro w
    have hl : Continuous (fun t : ℂ => encode e T w + t * R w t) :=
      continuous_const.add (continuous_id.mul (hc w))
    simpa [g] using (hl.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  refine mem_closure_of_tendsto hg ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : t ≠ 0 := ht
  have heq : g t = encode e (tri (fun u => (t^3)⁻¹ * c u)
      (fun u i => val (X u i) t)
      (fun u i => val (Y u i) t)
      (fun u i => val (Z u i) t)) := by
    funext w
    let i := e (w 0)
    let j := e (w 1)
    let k := e (w 2)
    have hs := val_sum t c (fun u => prod3 (X u i) (Y u j) (Z u k))
    rw [show (∑ u, c u • prod3 (X u i) (Y u j) (Z u k)) =
      pack 0 0 0 (T i j k) from h i j k] at hs
    have hp : ∑ u, c u * val (prod3 (X u i) (Y u j) (Z u k)) t =
        t^3 * T i j k := by simpa [pack, val] using hs.symm
    change T i j k + t * (∑ u, c u * remainder (X u i) (Y u j) (Z u k) t) =
      ∑ u, (t^3)⁻¹ * c u * val (X u i) t * val (Y u j) t * val (Z u k) t
    calc
      _ = (t^3)⁻¹ * ((∑ u, c u * val (prod3 (X u i) (Y u j) (Z u k)) t) +
          t^4 * (∑ u, c u * remainder (X u i) (Y u j) (Z u k) t)) := by
        rw [hp]
        field_simp
      _ = _ := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        rw [show (t^3)⁻¹ * c u * val (X u i) t * val (Y u j) t * val (Z u k) t =
          (t^3)⁻¹ * c u * (val (X u i) t * val (Y u j) t * val (Z u k) t) by ring,
          expand3]
        ring
  rw [heq]
  exact cubic_range ..

/-- Two adjacent interchanges suffice to check all three-slot permutations. -/
theorem symmetric_of_swaps (e : Fin n ≃ ι) (T : Cube ι)
    (h₁ : ∀ i j k, T i j k = T j i k)
    (h₂ : ∀ i j k, T i j k = T i k j) :
    Symmetric (encode e T) := by
  intro σ w
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  simp only [encode, Function.comp_apply]
  generalize σ 0 = i at *
  generalize σ 1 = j at *
  generalize σ 2 = k at *
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> grind

end TensorFrontiers.TR10.Cubic.Upper
