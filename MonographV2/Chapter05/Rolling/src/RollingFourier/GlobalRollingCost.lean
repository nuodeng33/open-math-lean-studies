module
public import RollingFourier.RollingRows
public import RollingFourier.RejectionCost
public import RollingFourier.Depth

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset OriginalIndex
noncomputable section

theorem uniform_rejection_total {ι : Type} (S : Finset ι) (j : ι→ℕ)
    (u K W L θ R eps h err : ι→ℝ) (u₀ C Cp : ℝ)
    (hu₀ : 0<u₀) (hC : 0≤C) (hCp : 0≤Cp)
    (hu : ∀ i∈S, u₀≤u i) (hK : ∀ i∈S, 0<K i) (hW : ∀ i∈S, 0<W i)
    (hL : ∀ i∈S, 0<L i) (hθ : ∀ i∈S, 0<θ i)
    (hR : ∀ i∈S, 0≤R i) (heps : ∀ i∈S, 0≤eps i) (hh : ∀ i∈S, 0≤h i)
    (herr : ∀ i∈S, 0≤err i)
    (htheta : ∀ i∈S, (u i)^4*(1/Real.sqrt 2)^(j i)*K i/W i≤θ i)
    (hexp : ∀ i∈S, h i≤C*L i*u i*((1/Real.sqrt 2)^(j i))^2)
    (hcount : ∀ i∈S, eps i≤Cp*((j i:ℝ)^2*K i/(θ i*L i*W i))*R i+err i) :
    ∃ C₀ : ℝ, 0≤C₀ ∧ (∑ i∈S, h i*eps i)≤C₀/u₀^3*(∑ i∈S,R i)+(∑ i∈S,h i*err i) := by
  obtain ⟨C₁,hC₁,H⟩ := uniform_level_cost S j u R u₀ hu₀ hu hR
  refine ⟨C*Cp*C₁,by positivity,?_⟩
  calc
    _ ≤ ∑ i∈S, (C*Cp*((j i:ℝ)^2*(1/Real.sqrt 2)^(j i)/(u i)^3)*R i+h i*err i) := by
      apply sum_le_sum
      intro i hi
      exact rejection_cost_one (j i) (u i) ((1/Real.sqrt 2)^(j i)) (K i) (W i) (L i) (θ i)
        (R i) (eps i) (h i) C Cp (err i) (by positivity) (hu₀.trans_le (hu i hi)) (by positivity)
        (hK i hi) (hW i hi) (hL i hi) (hθ i hi) (hR i hi) (heps i hi) (hh i hi) hC hCp (herr i hi)
        (htheta i hi) (hexp i hi) (hcount i hi)
    _ = C*Cp*(∑ i∈S, (j i:ℝ)^2*(1/Real.sqrt 2)^(j i)/(u i)^3*R i)+(∑ i∈S,h i*err i) := by
      rw [sum_add_distrib,mul_sum]
      congr 1
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      have H' := mul_le_mul_of_nonneg_left H (mul_nonneg hC hCp)
      have H'' := add_le_add_left H' (∑ i∈S,h i*err i)
      convert H'' using 1; ring
lemma SumTrace.exponent_sum {p q : Law} {d : ℕ} (s : SumTrace p d q) (h : ℕ) :
    ((s.tree.rows h).map (fun r=>(r.exponent:ℝ))).sum= (2*(h:ℝ))*((2:ℝ)^d-1) := by
  induction s generalizing h with
  | zero => simp [SumTrace.tree,RollingTree.rows]
  | @next d q prev step ih =>
    simp only [SumTrace.tree,RollingTree.rows,List.map_cons,List.sum_cons,RetainedLevel.row,ih,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
    ring

lemma PreparationTrace.exponent_sum {P : ℕ→Law} {d : ℕ→ℕ} {g : ℕ} {p : Law}
    (s : PreparationTrace P d g p) (h : ℕ) :
    ((s.tree.rows h).map (fun r=>(r.exponent:ℝ))).sum≤∑ i∈indices g, (2*(h:ℝ))*(2:ℝ)^(d i) := by
  classical
  induction s with
  | first cur =>
    rw [PreparationTrace.tree,cur.exponent_sum]
    have HI : indices 1={1} := by ext i; simp [indices]
    rw [HI,sum_singleton]
    nlinarith [show 0≤(h:ℝ) by positivity]
  | @next i old cur prev now merge ih =>
    simp only [PreparationTrace.tree,RollingTree.rows,List.map_cons,List.map_append,List.sum_cons,List.sum_append,RetainedLevel.row,Nat.cast_mul,Nat.cast_ofNat,now.exponent_sum]
    have HI : indices (i+1)=insert (i+1) (indices i) := by
      have H := prev.pos
      ext j
      simp [indices]
      omega
    rw [HI,sum_insert (by simp [indices])]
    linarith

lemma PreparationTrace.relative_price_bound {P : ℕ→Law} {d : ℕ→ℕ} {g : ℕ} {p : Law}
    (s : PreparationTrace P d g p) (h : ℕ) (n : ℝ) (hn : 0<n)
    (hrel : ∀ r∈s.tree.rows h, r.rel=n^(-1/5:ℝ)) :
    ((s.tree.rows h).map (fun r=>(r.exponent:ℝ)*r.rel)).sum≤
      n^(-1/5:ℝ)*(∑ i∈indices g, (2*(h:ℝ))*(2:ℝ)^(d i)) := by
  rw [list_sum_rows]
  have H := s.exponent_sum h
  rw [list_sum_rows] at H
  calc
    _ = n^(-1/5:ℝ)*(∑ i : Fin (s.tree.rows h).length, (((s.tree.rows h)[i.val]).exponent:ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [hrel _ (List.getElem_mem _)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left H (by positivity)
lemma tree_normalized_total {p : Law} (tree : RollingTree p) (h : ℕ) (n B lam X : ℝ)
    (hn : 0<n) (hB : 0≤B)
    (hcount : ((tree.rows h).length:ℝ)≤n^4/2)
    (herror : ∀ r∈tree.rows h, r.err≤2*n^(-12:ℝ))
    (hlinear : tree.linearPrice h≤lam*Real.log 2)
    (hX : X≤tree.price h*(B+tree.error h)) :
    X≤(2:ℝ)^lam*(B+n^(-8:ℝ)) := by
  have he := tree.error_bound h n hn hcount herror
  have hp : tree.price h≤(2:ℝ)^lam := by
    calc
      _ ≤ Real.exp (tree.linearPrice h) := tree.price_le_exp h
      _ ≤ Real.exp (lam*Real.log 2) := Real.exp_le_exp.2 hlinear
      _ = _ := by rw [Real.rpow_def_of_pos (by norm_num : 0<(2:ℝ)),mul_comm]
  have hnon : 0≤B+tree.error h := add_nonneg hB (tree.error_nonneg h)
  exact hX.trans ((mul_le_mul_of_nonneg_right hp hnon).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right he B) (by positivity)))

def samplingCharge {I : Type} (S : Finset I) (c : I→ℝ) (K : ℝ) : ℝ :=
  ∑ i∈S, max (2-c i/K) 0 / K

theorem samplingCharge_near {I : Type} (S : Finset I) (c : I→ℝ) (K θ : ℝ)
    (hK : 0<K) (hθ : 0≤θ) (hnear : ∀ i∈S, 2-θ≤c i/K) :
    samplingCharge S c K≤θ*(S.card:ℝ)/K := by
  unfold samplingCharge
  calc
    _ ≤ ∑ _∈S, θ/K := sum_le_sum fun i hi=>div_le_div_of_nonneg_right (max_le (by linarith [hnear i hi]) hθ) hK.le
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem samplingCharge_any {I : Type} (S : Finset I) (c : I→ℝ) (K : ℝ)
    (hK : 0<K) (hc : ∀ i∈S, 0≤c i) : samplingCharge S c K≤2*(S.card:ℝ)/K := by
  apply samplingCharge_near S c K 2 hK (by norm_num)
  intro i hi
  simpa using div_nonneg (hc i hi) hK.le

end
end MultiplicationBudget.RollingFourier
