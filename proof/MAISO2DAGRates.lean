module

public import MAISO2Rates
public import TestFinite

@[expose] public section

/-! §3 stated directly for binary DAGs and a positive-dimensional table
box. Every subset of the observables occurs, not just a single chosen mask.
The risk on this page uses the literal infimum of suprema. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}


open IndependentAdaptive IndependentCPT
variable {V : Type} [Fintype V] {ρ lam L d α : ℝ}

open MAIS.O2.Sparse
variable {P B : Type} [Fintype P] {W : B → Type} [∀ b, Fintype (W b)]
    {A : MatrixData K P W} {N : Family K}

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] [∀ i, Fintype (K i)] in
theorem mixture_norm (ha : normalized N A) (i : G) {x : Table (K i)} (hx : x ∈ N i)
    (b : B) {q : P → ℝ} (hq : q ∈ stdSimplex ℝ P) :
    ∑ w, |advantage A b q i x w| ≤ 1 := by
  unfold advantage
  refine le_trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Finset.sum_comm]
  refine le_trans ?_ hq.2.le
  apply Finset.sum_le_sum
  intro j _
  simp_rw [abs_mul,abs_of_nonneg (hq.1 j),←Finset.mul_sum]
  exact mul_le_of_le_one_right (hq.1 _) (ha i x hx b j)

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem eq1_lipschitz (ha : normalized N A) (i : G) {x : Table (K i)} (hx : x ∈ N i)
    (b : B) {q : P → ℝ} (hq : q ∈ stdSimplex ℝ P)
    (q' : P → ℝ) {p : W b → ℝ} (hp : p ∈ cube (W b)) (p' : W b → ℝ) :
    |r (advantage A b q i x) p - r (advantage A b q' i x) p| ≤ (∑ j, |q j-q' j|) ∧
    |r (advantage A b q i x) p - r (advantage A b q i x) p'| ≤ dist p p' := by
  constructor
  · refine abs_le.mpr ⟨?_,task_lip ha i hx b q q' hp⟩
    have ht := task_lip ha i hx b q' q hp
    simp_rw [abs_sub_comm (q' _) (q _)] at ht
    linarith
  · let v := advantage A b q i x
    unfold r
    rw [←Finset.sum_sub_distrib]
    have ht := mul_le_of_le_one_right (dist_nonneg (x:=p) (y:=p'))
      (mixture_norm ha i hx b hq)
    rw [Finset.mul_sum] at ht
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans ht)
    intro w _
    change |(max 0 (v w) - p w * v w) - (max 0 (v w) - p' w * v w)| ≤ _
    rw [sub_sub_sub_cancel_left,←sub_mul,abs_mul,abs_sub_comm,←Real.dist_eq]
    exact mul_le_mul_of_nonneg_right (dist_le_pi_dist p p' w) (abs_nonneg _)

#print axioms mixture_norm
#print axioms eq1_lipschitz

def boxInside (N : Family K) (ρ : ℝ) : Prop :=
  ∃ (i : G) (J : Finset (K i)) (x : Table (K i)), J.Nonempty ∧
    (∀ k ∈ J, x.val k+ρ ≤ 1) ∧
    ∀ y : Table (K i), (∀ k ∉ J, y.val k = x.val k) →
      (∀ k ∈ J, y.val k ∈ Icc (x.val k) (x.val k+ρ)) → y ∈ N i

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] [∀ i, Fintype (K i)] in
theorem box_segment {N : Family K} (hn : boxInside N ρ) (hp : 0 < ρ) :
    hasSegment N ρ ∧ active N := by
  obtain ⟨i,J,x,⟨j,hj⟩,hx,hs⟩ := hn
  have h (k : K i) : x.val k ∈ Icc (x.val k) (x.val k+ρ) :=
    ⟨le_rfl,le_add_of_nonneg_right hp.le⟩
  refine ⟨⟨i,j,x,hx _ hj,?_⟩,i,x,hs _ (fun _ _ => rfl) (fun k _ => h k)⟩
  intro y hy hl hu
  refine hs y (fun k hk => hy k (fun e => hk (e ▸ hj))) ?_
  intro k hk
  rcases eq_or_ne k j with rfl|hne
  · exact ⟨hl,hu⟩
  · rw [hy _ hne];exact h _

def masks (O : Finset V) (b : ↥O.powerset) := b.val

omit [Fintype V] in
theorem observations (O : Finset V) (b : ↥O.powerset) :
    (Fintype.card (Outcome (masks O) b):ℝ) ≤ 2^O.card := by
  have h : (b.val).card ≤ O.card := Finset.card_le_card (Finset.mem_powerset.mp b.property)
  have hcard : Fintype.card (Outcome (masks O) b) = (2:ℕ)^b.val.card := by
    norm_num [Outcome,masks]
  rw [hcard,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h

theorem transform_size (O : Finset V) :
    Fintype.card (Coord (Profile V) (Outcome (masks O))) =
      4^Fintype.card V * 3^O.card := by
  rw [Fintype.card_sigma]
  have h : (∑ b : ↥O.powerset, (2:ℕ)^b.val.card) = 3^O.card := by
    rw [Finset.sum_coe_sort O.powerset (fun s => (2:ℕ)^s.card)]
    simpa using (Finset.prod_one_add (f:=fun _ => (2:ℕ)) O).symm
  rw [←h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  norm_num [Profile,Outcome,masks]

theorem original_rates [Nonempty G] (pa : G → V → Finset V) (O : Finset V)
    (u : (V → Bool) → Bool → ℝ) (N : Family (Rows pa))
    (hrank : ∀ i, ∃ rank : V → ℕ, ∀ k, ∀ j ∈ pa i k, rank j < rank k)
    (hU : ∀ y, |u y true - u y false| ≤ 1)
    (ha : hardAnchors N (binary pa (masks O) u) lam)
    (hi : local_id N (binary pa (masks O) u) L d) (hd : 0 < d)
    (hα : 0 < α) (hu : α ≤ lam/2) (hl : lam ≤ 1)
    (hs : boxInside N ρ) (hρ : 0 < ρ) :
    let A := binary pa (masks O) u
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ δ : ℝ, 0 ≤ δ →
      1024*inverseConst (2^O.card) L d*δ/α ≤ ε →
      ∀ ζ ∈ Ico (0:ℝ) (1/2), ∃ n : ℕ,
        IsLeast {n : ℕ | minimax (experiment N A δ) ζ n ≤ ε} n ∧
        Real.log (1/ε)/2 ≤ n*(1-2*ζ)^2 ∧
        (n:ℝ)*(1-2*ζ)^2 ≤ 219*(4^Fintype.card V * 3^O.card)*Real.log (1/ε) := by
  obtain ⟨hs',hn⟩ := box_segment hs hρ
  obtain ⟨ε₀,he,h⟩ := robust_rates ha (normalized_DAG pa (masks O) u hrank hU N)
    hi hd (by positivity : (0:ℝ) < 2^O.card) (observations O) hα hu hl hs' hρ
  refine ⟨ε₀,he,?_⟩
  intro ε hε δ hδ hlt ζ hz
  obtain ⟨n,hn',hl',hu'⟩ := h ε hε δ hδ hlt ζ hz
  have eq := funext (exactly _ (possible hn (binary pa (masks O) u) hδ) ζ hz)
  refine ⟨n,?_,hl',?_⟩
  · simpa only [eq] using hn'
  · rw [tests,Fintype.card_prod,transform_size,Fintype.card_fin] at hu'
    push_cast at hu'
    linarith only [hu']

#print axioms transform_size
#print axioms original_rates

end
end MAIS.O2.Radius
