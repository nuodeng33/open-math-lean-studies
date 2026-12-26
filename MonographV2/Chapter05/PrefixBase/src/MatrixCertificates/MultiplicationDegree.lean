module

public import Mathlib.Tactic
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

/-! Degree certificates for univariate polynomials computed with free linear
combinations and a bounded number of products. All degrees below are natural
degrees, so zero is safely treated as having degree zero. -/
namespace MultiplicationBudget

open Polynomial

variable {K : Type*} [Field K]

abbrev Space (K : Type*) [Field K] := Submodule K K[X]

/-- Exactly n further multiplication gates; a gate can be redundant. -/
inductive Computes {K : Type*} [Field K] : Space K → ℕ → K[X] → Prop where
  | finish {V p} (hp : p ∈ V) : Computes V 0 p
  | gate {V n p f g} (hf : f ∈ V) (hg : g ∈ V)
      (rest : Computes (V ⊔ Submodule.span K {f * g}) n p) : Computes V (n + 1) p

private theorem split_gate {V : Space K} {u y : K[X]}
    (h : y ∈ V ⊔ Submodule.span K {u}) :
    ∃ v ∈ V, ∃ c : K, y = v + c • u := by
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨v, hv, c, rfl⟩

private theorem gate_bound {V : Space K} {f g : K[X]} {B : ℕ}
    (h : ∀ p ∈ V, p.natDegree ≤ B) (hf : f ∈ V) (hg : g ∈ V) :
    ∀ p ∈ V ⊔ Submodule.span K {f*g}, p.natDegree ≤ 2*B := by
  intro p hp
  obtain ⟨v,hv,c,rfl⟩ := split_gate hp
  have hsum := natDegree_add_le v (c • (f*g))
  have hprod := natDegree_mul_le (p := f) (q := g)
  have hsmul := natDegree_smul_le c (f*g)
  have := h f hf
  have := h g hg
  have := h v hv
  omega

private theorem computes_bound {V : Space K} {n : ℕ} {p : K[X]} (h : Computes V n p)
    (B : ℕ) (hb : ∀ v ∈ V, v.natDegree ≤ B) : p.natDegree ≤ 2^n * B := by
  induction h generalizing B with
  | finish hp => simpa using hb _ hp
  | gate hf hg _ ih =>
    have hd := ih (2*B) (gate_bound hb hf hg)
    simpa only [pow_succ, Nat.mul_assoc] using hd

private def prev (s : Finset ℕ) (a : ℕ) : ℕ :=
  (s.filter (· < a)).sup id

private theorem le_prev {s : Finset ℕ} {i a : ℕ} (hi : i ∈ s) (hlt : i < a) :
    i ≤ prev s a := Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hi,hlt⟩)

/-- Eliminate the leading coefficient of one polynomial by another of the
same positive degree. The remainder is still in the same available space. -/
private theorem cancel_lead {V : Space K} {s : Finset ℕ} (cover : ∀ p ∈ V, p.natDegree ∈ s)
    {f g : K[X]} (hf : f ∈ V) (hg : g ∈ V) (hd : f.natDegree = g.natDegree)
    (hpos : 0 < f.natDegree) :
    ∃ c : K, ∃ u : K[X], u.natDegree ≤ prev s f.natDegree ∧ f = c • g + u := by
  have f0 : f ≠ 0 := by intro e; simp [e] at hpos
  have g0 : g ≠ 0 := by intro e; simp [e] at hd; omega
  let c : K := f.leadingCoeff / g.leadingCoeff
  have c0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr f0) (leadingCoeff_ne_zero.mpr g0)
  have hc : (c • g).natDegree = g.natDegree := by rw [smul_eq_C_mul, natDegree_C_mul c0]
  have deg : f.degree = (c • g).degree := by
    rw [degree_eq_natDegree f0, degree_eq_natDegree (smul_ne_zero c0 g0), hc, hd]
  have lc : f.leadingCoeff = (c • g).leadingCoeff := by
    simp [smul_eq_C_mul, leadingCoeff_mul, c, g0]
  have hlt := degree_sub_lt_left deg f0 lc
  let u := f - c • g
  refine ⟨c,u,?_,by dsimp [u]; abel⟩
  by_cases e : u = 0
  · simp [e]
  apply le_prev (cover _ (V.sub_mem hf (V.smul_mem c hg)))
  apply (natDegree_lt_iff_degree_lt e).mpr
  simpa only [degree_eq_natDegree f0] using hlt

private def extend (s : Finset ℕ) (hist : Finset (ℕ × ℕ)) (a b : ℕ) : Finset ℕ :=
  if a = 0 ∨ b = 0 then s
  else if (a,b) ∈ hist then
    s ∪ Finset.range (max (prev s a + b) (a + prev s b) + 1)
  else if a + b ∈ s then s ∪ Finset.range (a + b + 1)
  else insert (a+b) s

private def HValid (V : Space K) (hist : Finset (ℕ × ℕ)) :=
  ∀ ab ∈ hist, ∃ f ∈ V, ∃ g ∈ V, f.natDegree = ab.1 ∧ g.natDegree = ab.2 ∧ f*g ∈ V

private theorem append_valid {V : Space K} {history : Finset (ℕ × ℕ)}
    (h : HValid V history) {f g : K[X]} (hf : f ∈ V) (hg : g ∈ V) :
    HValid (V ⊔ Submodule.span K {f*g}) (insert (f.natDegree,g.natDegree) history) := by
  intro ab hab
  have lift : V ≤ V ⊔ Submodule.span K {f*g} := le_sup_left
  have liftG : Submodule.span K {f*g} ≤ V ⊔ Submodule.span K {f*g} := le_sup_right
  rcases Finset.mem_insert.mp hab with rfl | hold
  · exact ⟨f,lift hf,g,lift hg,rfl,rfl,liftG (Submodule.mem_span_singleton_self _)⟩
  · obtain ⟨u,hu,v,hv,h1,h2,h3⟩ := h ab hold
    exact ⟨u,lift hu,v,lift hv,h1,h2,lift h3⟩

private theorem covered_small_add {V : Space K} {s : Finset ℕ}
    (cover : ∀ p ∈ V, p.natDegree ∈ s) {k : ℕ} {v w : K[X]}
    (hv : v ∈ V) (hw : w.natDegree ≤ k) :
    (v+w).natDegree ∈ s ∪ Finset.range (k+1) := by
  by_cases h : w.natDegree < v.natDegree
  · exact Finset.mem_union_left _ ((natDegree_add_eq_left_of_natDegree_lt h).symm ▸ cover _ hv)
  · apply Finset.mem_union_right
    exact Finset.mem_range.mpr (by have := natDegree_add_le v w; omega)

private theorem step_cover {V : Space K} {s : Finset ℕ} {H : Finset (ℕ × ℕ)}
    (cover : ∀ p ∈ V, p.natDegree ∈ s) (old : HValid V H)
    {f g : K[X]} (hf : f ∈ V) (hg : g ∈ V) :
    ∀ p ∈ V ⊔ Submodule.span K {f*g}, p.natDegree ∈ extend s H f.natDegree g.natDegree := by
  intro p hp
  obtain ⟨v,hv,c,rfl⟩ := split_gate hp
  by_cases hconst : f.natDegree = 0 ∨ g.natDegree = 0
  · rw [extend,ite_eq_left hconst]
    apply cover _ (V.add_mem hv (V.smul_mem c ?_))
    rcases hconst with h | h
    · rw [eq_C_of_natDegree_eq_zero h, ← smul_eq_C_mul]; exact V.smul_mem _ hg
    · rw [mul_comm, eq_C_of_natDegree_eq_zero h, ← smul_eq_C_mul]; exact V.smul_mem _ hf
  have fpos : 0 < f.natDegree := by omega
  have gpos : 0 < g.natDegree := by omega
  have f0 : f ≠ 0 := by intro e; simp [e] at fpos
  have g0 : g ≠ 0 := by intro e; simp [e] at gpos
  have hdeg := natDegree_mul f0 g0
  rw [extend, ite_eq_right hconst]
  by_cases seen : (f.natDegree,g.natDegree) ∈ H
  · rw [ite_eq_left seen]
    obtain ⟨F,hF,G,hG,df,dg,hFG⟩ := old _ seen
    change F.natDegree = f.natDegree at df
    change G.natDegree = g.natDegree at dg
    obtain ⟨a,u,hu,fu⟩ := cancel_lead cover hf hF df.symm fpos
    obtain ⟨b,w,hw,gw⟩ := cancel_lead cover hg hG dg.symm gpos
    let err := u*g + (a • F)*w
    have herr : err.natDegree ≤ max (prev s f.natDegree + g.natDegree)
        (f.natDegree + prev s g.natDegree) := by
      dsimp only [err]
      apply (natDegree_add_le ..).trans
      exact max_le_max (natDegree_mul_le.trans (add_le_add_left hu _))
        (natDegree_mul_le.trans (add_le_add ((natDegree_smul_le a F).trans df.le) hw))
    have eq : v + c • (f*g) = (v + (c*(a*b)) • (F*G)) + c • err := by
      dsimp [err]
      rw [fu, gw]
      simp only [smul_eq_C_mul, map_mul]
      ring
    rw [eq]
    exact covered_small_add cover (V.add_mem hv (V.smul_mem _ hFG))
      ((natDegree_smul_le c err).trans herr)
  rw [ite_eq_right seen]
  by_cases hold : f.natDegree + g.natDegree ∈ s
  · rw [ite_eq_left hold]
    exact covered_small_add cover hv ((natDegree_smul_le c (f*g)).trans hdeg.le)
  rw [ite_eq_right hold]
  by_cases cz : c = 0
  · rw [cz, zero_smul, add_zero]
    exact Finset.mem_insert_of_mem (cover _ hv)
  have dc : (c • (f*g)).natDegree = f.natDegree + g.natDegree := by
    rw [smul_eq_C_mul, natDegree_C_mul cz, hdeg]
  rcases lt_or_gt_of_ne (show v.natDegree ≠ (c • (f*g)).natDegree by
    intro e; exact hold (dc ▸ e ▸ cover _ hv)) with h | h
  · rw [natDegree_add_eq_right_of_natDegree_lt h, dc]; simp
  · rw [natDegree_add_eq_left_of_natDegree_lt h]; exact Finset.mem_insert_of_mem (cover _ hv)

def allowedSix (d : ℕ) : Prop := d ≤ 28 ∨ d ∈ ([30,32,33,34,36,40,48,64] : List ℕ)
instance (d : ℕ) : Decidable (allowedSix d) := by unfold allowedSix; infer_instance

-- Swapping the operands does not change the added subspace. The reverse
-- branch in safe_sound therefore gives an actual witness for the sorted pair.
private def safe (n : ℕ) (s : Finset ℕ) (hist : Finset (ℕ × ℕ)) : Bool :=
  match n with
  | 0 => decide (∀ a ∈ s, allowedSix a)
  | n+1 =>
    if 2^(n+1) * s.sup id ≤ 28 then true
    else decide (∀ a ∈ s, ∀ b ∈ s, a ≤ b →
      safe n (extend s hist a b) (insert (a,b) hist) = true)

private theorem safe_sound {V : Space K} {n : ℕ} {p : K[X]} (prog : Computes V n p)
    (s : Finset ℕ) (hist : Finset (ℕ×ℕ))
    (cover : ∀ v ∈ V, v.natDegree ∈ s) (old : HValid V hist)
    (checked : safe n s hist = true) : allowedSix p.natDegree := by
  induction prog generalizing s hist with
  | finish hp =>
    exact (of_decide_eq_true checked) _ (cover _ hp)
  | @gate V n p f g hf hg rest ih =>
    by_cases cap : 2^(n+1) * s.sup id ≤ 28
    · apply Or.inl
      exact (computes_bound (Computes.gate hf hg rest) (s.sup id)
        (fun v hv => Finset.le_sup (f := id) (cover v hv))).trans cap
    rw [safe,ite_eq_right cap] at checked
    rcases le_total f.natDegree g.natDegree with ord | ord
    · apply ih _ _ (step_cover cover old hf hg) (append_valid old hf hg)
      exact (of_decide_eq_true checked) _ (cover _ hf) _ (cover _ hg) ord
    · rw [mul_comm f g] at ih
      apply ih _ _ (step_cover cover old hg hf) (append_valid old hg hf)
      exact (of_decide_eq_true checked) _ (cover _ hg) _ (cover _ hf) ord

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Starting with arbitrary linear polynomials is exactly the free-linear
initial stage span{1,X}; allowing all of them only strengthens the exclusion. -/
theorem degree_allowed_at_most_six {V : Space K} {p : K[X]} {n : ℕ}
    (nle : n ≤ 6) (linear : ∀ v ∈ V, v.natDegree ≤ 1)
    (prog : Computes V n p) : allowedSix p.natDegree := by
  have cover : ∀ v ∈ V, v.natDegree ∈ ({0,1} : Finset ℕ) := by
    intro v hv
    have h := linear v hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  apply safe_sound prog {0,1} ∅ cover (by intro a h; simp at h)
  interval_cases n <;> decide +kernel

theorem no_degree_31_at_most_six {V : Space K} {p : K[X]} {n : ℕ}
    (nle : n ≤ 6) (linear : ∀ v ∈ V, v.natDegree ≤ 1)
    (prog : Computes V n p) : p.natDegree ≠ 31 := by
  intro h
  have bad := degree_allowed_at_most_six nle linear prog
  rw [h] at bad
  exact (by decide : ¬ allowedSix 31) bad

theorem no_degree_29_at_most_six {V : Space K} {p : K[X]} {n : ℕ}
    (nle : n ≤ 6) (linear : ∀ v ∈ V, v.natDegree ≤ 1)
    (prog : Computes V n p) : p.natDegree ≠ 29 := by
  intro h
  have bad := degree_allowed_at_most_six nle linear prog
  rw [h] at bad
  exact (by decide : ¬ allowedSix 29) bad

end MultiplicationBudget
#print axioms MultiplicationBudget.degree_allowed_at_most_six
