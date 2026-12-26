module
public import RollingFourier.ActualReplay

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset CutRanks Variations Specialization ProjectiveSections LocalFlags
noncomputable section

/-- D available ordinary steps, possibly separated by other monotone
actual extensions, double the D-th-largest threshold. -/
theorem sparse_warmup_doubles (S : ℕ → Finset ℕ) (z : ℕ → ℕ) (G : Finset ℕ) (N D M : ℕ)
    (hmono : ∀ i<N, S i ⊆ S (i+1))
    (hnew : ∀ i<N, i∈G → z i ∉ S i ∧ z i∈S (i+1))
    (hlarge : ∀ i<N, i∈G → D ≤ ((S i).filter fun a => M≤a).card → 2*M≤z i)
    (hstart : D ≤ ((S 0).filter fun a => M≤a).card)
    (hG : D ≤ ((range N).filter fun i => i∈G).card) :
    D ≤ ((S N).filter fun a => 2*M≤a).card := by
  classical
  have hstart' (i : ℕ) (hi : i≤N) : D ≤ ((S i).filter fun a => M≤a).card := by
    induction i with
    | zero => exact hstart
    | succ i ih => exact (ih (by omega)).trans (card_le_card (filter_subset_filter _ (hmono i (by omega))))
  have H (i : ℕ) (hi : i≤N) : ((range i).filter fun j => j∈G).card ≤
      ((S i).filter fun a => 2*M≤a).card := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hm := hmono i (by omega)
      have hf := filter_subset_filter (fun a => 2*M≤a) hm
      have hI := ih (by omega)
      rw [range_add_one,filter_insert]
      by_cases hg : i∈G
      · simp only [hg, ↓reduceIte]; rw [card_insert_of_notMem (fun ha => not_lt_of_ge (Nat.le_refl i) (mem_range.1 (mem_filter.1 ha).1))]
        obtain ⟨hout,hin⟩ := hnew i (by omega) hg
        have hz := hlarge i (by omega) hg (hstart' i (by omega))
        have hsub : insert (z i) ((S i).filter fun a => 2*M≤a) ⊆ (S (i+1)).filter fun a => 2*M≤a :=
          insert_subset_iff.mpr ⟨mem_filter.2 ⟨hin,hz⟩,hf⟩
        have hc := card_le_card hsub
        rw [card_insert_of_notMem (fun ha => hout (mem_filter.1 ha).1)] at hc
        omega
      · simp only [hg, ↓reduceIte]
        exact hI.trans (card_le_card hf)
  exact hG.trans (H N le_rfl)

variable {K : Type} [Field K] [CharZero K]

/-- Actual deterministic prefix, ordinary on chosen available positions.
Other replay actions may vary arbitrarily and never remove pivots. -/
theorem actual_sparse_warmup {P : Route K} {n bound p : ℕ} (valid : P.Valid bound n)
    (s : Reach P p) (act : ℕ → Option (ℕ×ℕ)) (N D M : ℕ) (hN : p+N≤n)
    (G : Finset ℕ) (hAvailable : ∀ i<N, i∈G → P.loss ⊤ (p+i)<D)
    (hOrd : ∀ i<N, i∈G → act i=none)
    (hstart : D ≤ (s.val.filter fun a => M≤a).card)
    (hG : D ≤ ((range N).filter fun i => i∈G).card) :
    D ≤ ((replayPrefix valid s act N hN).val.filter fun a => 2*M≤a).card := by
  classical
  let S : ℕ → Finset ℕ := fun i => if h : p+i≤n then (replayPrefix valid s act i h).val else ∅
  let z : ℕ → ℕ := fun i => if h : p+i<n then
      (choose_gate_plan valid h (replayPrefix valid s act i h.le).property).z else 0
  have hS (i : ℕ) (hi : i≤N) : S i=(replayPrefix valid s act i (by omega)).val := by simp [S,show p+i≤n by omega]
  have hz (i : ℕ) (hi : i<N) : z i=(choose_gate_plan valid (by omega : p+i<n)
      (replayPrefix valid s act i (by omega)).property).z := by simp [z,show p+i<n by omega]
  have h := sparse_warmup_doubles S z G N D M
    (fun i hi => by rw [hS i hi.le,hS (i+1) (by omega)]; exact replayPrefix_mono valid s act i (by omega))
    (fun i hi hg => by
      rw [hS i hi.le,hS (i+1) (by omega),hz i hi]
      let q := replayPrefix valid s act i (by omega)
      let g := choose_gate_plan valid (by omega : p+i<n) q.property
      change g.z∉q.val ∧ g.z∈(replayStep valid (by omega) q (act i)).val
      rw [hOrd i hi hg,replayStep_none]
      exact ⟨g.select.fresh,mem_insert_self _ _⟩)
    (fun i hi hg hmany => by
      rw [hS i hi.le] at hmany
      rw [hz i hi]
      exact ((choose_gate_plan valid (by omega : p+i<n) (replayPrefix valid s act i (by omega)).property).select.large
        (hAvailable i hi hg) hmany).2)
    (by rw [hS 0 (Nat.zero_le _)]; exact hstart) hG
  simpa only [hS N le_rfl] using h

/-- Every positive old pivot ≤ the established threshold is an input
eligible for the actual next gate's forbidden-list budget. -/
theorem actual_threshold_contains {P : Route K} {i D M : ℕ} {S : Finset ℕ}
    (g : GatePlan P i S) (hcost : P.loss ⊤ i<D)
    (hM : D ≤ (S.filter fun a => M≤a).card)
    {x : ℕ} (hx : x∈S) (hpos : 0<x) (hbound : x≤M) :
    x∈positive S (threshold g.a g.b g.z) := by
  exact mem_filter.2 ⟨hx,hpos,hbound.trans (g.select.large hcost hM).1⟩
theorem sparse_warmup_blocks (S : ℕ→Finset ℕ) (z : ℕ→ℕ) (G : Finset ℕ) (D M : ℕ)
    (cut : ℕ→ℕ) (hcut : cut 0=0) (hcuts : Monotone cut) (k : ℕ)
    (hmono : ∀ i<cut k, S i⊆S (i+1))
    (hnew : ∀ i<cut k, i∈G → z i∉S i ∧ z i∈S (i+1))
    (hlarge : ∀ i<cut k, i∈G → ∀ B, D≤((S i).filter fun a=>B≤a).card → 2*B≤z i)
    (hG : ∀ j<k, D≤((range (cut (j+1)-cut j)).filter fun i => cut j+i∈G).card)
    (hstart : D≤((S 0).filter fun a=>M≤a).card) :
    D≤((S (cut k)).filter fun a=>2^k*M≤a).card := by
  have H : ∀ j≤k, D≤((S (cut j)).filter fun a=>2^j*M≤a).card := by
    intro j hj
    induction j with
    | zero => simpa [hcut] using hstart
    | succ j ih =>
      have hle : cut j≤cut (j+1) := hcuts (Nat.le_succ j)
      let N := cut (j+1)-cut j
      have hN : cut j+N=cut (j+1) := by dsimp [N]; omega
      let G' := (range N).filter fun i=>cut j+i∈G
      have hmem (i : ℕ) (hi : i<N) (hg : i∈G') : cut j+i∈G := (mem_filter.1 hg).2
      have htime (i : ℕ) (hi : i<N) : cut j+i<cut k := by
        have hc : cut (j+1)≤cut k := hcuts hj
        omega
      have H' := sparse_warmup_doubles (fun i=>S (cut j+i)) (fun i=>z (cut j+i)) G' N D (2^j*M)
        (fun i hi=>by simpa [Nat.add_assoc] using hmono _ (htime i hi))
        (fun i hi hg=>by simpa [Nat.add_assoc] using hnew _ (htime i hi) (hmem i hi hg))
        (fun i hi hg hh=>hlarge _ (htime i hi) (hmem i hi hg) _ hh)
        (by simpa using ih (by omega))
        (by convert hG j (by omega) using 2; ext i; simp [G', N])
      rw [hN,show 2*(2^j*M)=2^(j+1)*M by rw [pow_succ]; ring] at H'
      exact H'
  exact H k le_rfl

/-- Two positive inputs bounded by a common dyadic scale give a positive
sum at most the next scale. -/
theorem dyadic_sum_support (M j x y : ℕ) (hx : 0<x) (hy : 0<y)
    (hx' : x≤2^j*M) (hy' : y≤2^j*M) : 0<x+y ∧ x+y≤2^(j+1)*M := by
  constructor
  · omega
  · rw [show 2^(j+1)*M=2*(2^j*M) by rw [pow_succ]; ring]
    omega
end
end MultiplicationBudget.RollingFourier
