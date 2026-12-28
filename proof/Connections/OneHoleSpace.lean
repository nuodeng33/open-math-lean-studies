module

public import Connections.OneHoleRoot

/-! The first three gates prepare the one-hole subspace. The last two
are isolated as ordinary multiplication gates with free linear readout. -/

public section

namespace MultiplicationBudget.OneHole
open Polynomial
noncomputable section

@[expose] def Fits (a b : ℝ) (p : ℝ[X]) : Prop :=
  p.natDegree ≤ 5 ∧ p.coeff 3 = a * p.coeff 4 + b * p.coeff 5

private def quartic (a : ℝ) : ℝ[X] := X^4 + C a * X^3
private def quintic (b : ℝ) : ℝ[X] := X^5 + C b * X^3

private theorem scale_mem {V : Space ℝ} {p : ℝ[X]} (z : ℝ) (h : p ∈ V) :
    C z * p ∈ V := by
  rw [← smul_eq_C_mul]
  exact V.smul_mem _ h

private theorem const_mem {V : Space ℝ} (one : (1:ℝ[X]) ∈ V) (c : ℝ) : C c ∈ V := by
  simpa using scale_mem c one

private theorem generate {V : Space ℝ} {a b : ℝ}
    (one : (1:ℝ[X]) ∈ V) (x : X ∈ V) (x2 : X^2 ∈ V)
    (w : quartic a ∈ V) (q : quintic b ∈ V) {p : ℝ[X]} (h : Fits a b p) : p ∈ V := by
  obtain ⟨deg, eq⟩ := h
  have repr : p = C (p.coeff 0) + C (p.coeff 1)*X + C (p.coeff 2)*X^2 +
      C (p.coeff 4)*quartic a + C (p.coeff 5)*quintic b := by
    calc
      p = ∑ i ∈ Finset.range 6, C (p.coeff i)*X^i :=
        p.as_sum_range_C_mul_X_pow' (by omega)
      _ = _ := by
        norm_num [Finset.sum_range_succ, eq, quartic, quintic]
        ring
  rw [repr]
  exact V.add_mem (V.add_mem (V.add_mem (V.add_mem (const_mem one _)
    (scale_mem _ x)) (scale_mem _ x2)) (scale_mem _ w)) (scale_mem _ q)

private theorem gate {V : Space ℝ} {f g p : ℝ[X]} {n : ℕ}
    (hf : f ∈ V) (hg : g ∈ V)
    (rest : ∀ W : Space ℝ, V ≤ W → f*g ∈ W → Computes W n p) :
    Computes V (n+1) p :=
  .gate hf hg (rest _ le_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))

private theorem prefix_three {p : ℝ[X]} (a b : ℝ)
    (rest : ∀ V : Space ℝ, (1:ℝ[X]) ∈ V → (∀ q, Fits a b q → q ∈ V) → Computes V 2 p) :
    Computes (inputs ℝ) 5 p := by
  have one : (1:ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  have x : (X:ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  apply gate x x
  intro U inU xx
  have xx' : (X:ℝ[X])^2 ∈ U := by rwa [pow_two]
  apply gate xx' (U.add_mem xx' (scale_mem a (inU x)))
  intro V inV product
  have w : quartic a ∈ V := by
    rw [show quartic a = (X:ℝ[X])^2 * (X^2 + C a * X) by unfold quartic; ring]
    exact product
  apply gate (V.add_mem w (scale_mem (b+a^2) (inV xx'))) (inV (inU x))
  intro W inW last
  have q : quintic b ∈ W := by
    rw [show quintic b = (quartic a + C (b+a^2) * X^2)*X - C a * quartic a by
      simp only [quintic,quartic,map_add,map_pow]; ring]
    exact W.sub_mem last (scale_mem a (inW w))
  have one' := inW (inV (inU one))
  exact rest W one' (fun _ => generate one' (inW (inV (inU x))) (inW (inV xx')) (inW w) q)

/-- Complete the square twice. The scalars are fixed before the circuit
is evaluated, so division and square root are never additional gates. -/
theorem five_products {p J K M N : ℝ[X]} {a b u : ℝ}
    (hu : 0 < u) (hk : Fits a b K) (hw : Fits a b (J + C u * (J^2-p) - K^2))
    (hm : Fits a b M) (hn : Fits a b N) (he : Fits a b (J - M^2 + N^2)) :
    Computes (inputs ℝ) 5 p := by
  apply prefix_three a b
  intro V one mem
  apply gate (V.sub_mem (mem _ hm) (mem _ hn)) (V.add_mem (mem _ hm) (mem _ hn))
  intro W incl prod
  have j : J ∈ W := by
    have hh := W.add_mem prod (incl (mem _ he))
    rwa [show (M-N)*(M+N)+(J-M^2+N^2)=J by ring] at hh
  let c := 1/(2*u)
  let s := Real.sqrt (1/u)
  have ss : s^2 = 1/u := Real.sq_sqrt (by positivity)
  have base := W.add_mem j (const_mem (incl one) c)
  have diff := scale_mem s (incl (mem _ hk))
  apply gate (W.sub_mem base diff) (W.add_mem base diff)
  intro Z up last
  apply Computes.finish
  have residual := scale_mem (1/u) (up (incl (mem _ hw)))
  have offset := const_mem (up (incl one)) (c^2)
  have hh := Z.sub_mem (Z.sub_mem last offset) residual
  have eq : (J+C c-C s*K)*(J+C c+C s*K)-C (c^2) -
      C (1/u)*(J+C u*(J^2-p)-K^2) = p := by
    have cm : C (1/u) * C u = (1:ℝ[X]) := by rw [← map_mul, one_div_mul_cancel hu.ne', map_one]
    have cc : 2 * C c = (C (1/u) : ℝ[X]) := by
      rw [← map_ofNat (f := C), ← map_mul]
      congr 1
      unfold c
      field_simp
    have cs : (C s : ℝ[X])^2 = C (1/u) := by rw [← map_pow,ss]
    rw [map_pow]
    linear_combination J * cc - (K^2) * cs - (J^2-p) * cm
  rwa [eq] at hh

end
end MultiplicationBudget.OneHole
