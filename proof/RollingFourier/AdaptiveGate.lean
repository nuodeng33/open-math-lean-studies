module
public import RollingFourier.HistoryAction
public import RollingFourier.ActualRejectionMass
public import RollingFourier.SparseWarmup

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset MeasureTheory OriginalOuter CutRanks Variations Specialization ProjectiveSections LocalFlags
noncomputable section
variable {A : Type}

open Classical in
def globalHistoryAction (gate : ℕ → ℕ) (h : RevealedHistory A) (x y : A → ℕ) (j : ℕ) : Option (ℕ×ℕ) :=
  if H : ∃ i, gate i=j then historyAction h x y (Classical.choose H) else none

lemma globalHistoryAction_at (gate : ℕ → ℕ) (hg : StrictMono gate)
    (h : RevealedHistory A) (x y : A → ℕ) (i : ℕ) :
    globalHistoryAction gate h x y (gate i)=historyAction h x y i := by
  classical
  unfold globalHistoryAction
  let H : ∃ j, gate j=gate i := ⟨i,rfl⟩
  simp only [H, ↓reduceDIte]
  rw [hg.injective (Classical.choose_spec H)]

lemma globalHistoryAction_stable (gate : ℕ → ℕ) (hg : StrictMono gate)
    (W : ℕ) (allowed : RevealedHistory A → A → Bool) (coin : ℕ → Bool) (proposal : ℕ → A)
    (x y : A → ℕ) (N i j : ℕ) (hi : i≤N) (hj : j<gate i) :
    globalHistoryAction gate (revealHistory W allowed coin proposal N) x y j =
    globalHistoryAction gate (revealHistory W allowed coin proposal i) x y j := by
  classical
  unfold globalHistoryAction
  split
  · rename_i H
    have hlt : Classical.choose H < i := hg.lt_iff_lt.mp (by rw [Classical.choose_spec H]; exact hj)
    exact actual_history_action_stable W allowed coin proposal x y N i _ (hlt.trans_le hi) hlt
  · rfl

variable {K : Type} [Field K] [CharZero K]

def adaptiveAllowed {P : Route K} {n bound p : ℕ} (valid : P.Valid bound n) (s : Reach P p)
    (gate : ℕ → ℕ) (x y : A → ℕ) (h : RevealedHistory A) (a : A) : Bool :=
  if H : p+gate h.coins.length<n then
    let q := replayPrefix valid s (globalHistoryAction gate h x y) (gate h.coins.length) H.le
    let g := choose_gate_plan valid H q.property
    decide (x a∈g.F ∧ y a∈g.G (x a))
  else true

def adaptiveCost {P : Route K} {n bound p : ℕ} (valid : P.Valid bound n) (s : Reach P p)
    (gate : ℕ → ℕ) (x y : A → ℕ) (h : RevealedHistory A) : ℝ :=
  if H : p+gate h.coins.length<n then
    let q := replayPrefix valid s (globalHistoryAction gate h x y) (gate h.coins.length) H.le
    let g := choose_gate_plan valid H q.property
    ((P.loss ⊤ (p+gate h.coins.length)-charge q.val g.a g.b g.z:ℕ):ℝ)
  else 0

/-- At a genuine past candidate, computing the actual state from the
final history equals computing it from the actual revealed history.
Hence ordinary cost and allowed pairs at that candidate use no future
trial or proposal. -/
lemma adaptive_state_frozen {P : Route K} {n bound p : ℕ} (valid : P.Valid bound n) (s : Reach P p)
    (gate : ℕ → ℕ) (hg : StrictMono gate) (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (coin : ℕ → Bool) (proposal : ℕ → A) (x y : A → ℕ) (N i : ℕ) (hi : i≤N)
    (hgate : p+gate i≤n) :
    replayPrefix valid s (globalHistoryAction gate (revealHistory W allowed coin proposal N) x y) (gate i) hgate =
    replayPrefix valid s (globalHistoryAction gate (revealHistory W allowed coin proposal i) x y) (gate i) hgate := by
  apply replayPrefix_depends
  intro j hj
  exact globalHistoryAction_stable gate hg W allowed coin proposal x y N i j hi hj
theorem adaptive_retained_pivots {P : Route K} {n bound p : ℕ} (valid : P.Valid bound n) (s : Reach P p)
    (gate : ℕ → ℕ) (hg : StrictMono gate) (W N M : ℕ) (hcut : p+M≤n)
    (hgate : ∀ i<N, gate i<M) (coin : ℕ → Bool) (proposal : ℕ → A) (x y : A → ℕ) :
    let allowed := adaptiveAllowed valid s gate x y
    let H := revealHistory W allowed coin proposal N
    ∀ j∈H.retained, x (proposal j)+y (proposal j)∈
      (replayPrefix valid s (globalHistoryAction gate H x y) M hcut).val := by
  classical
  dsimp only
  let allowed := adaptiveAllowed valid s gate x y
  let H := revealHistory W allowed coin proposal N
  let act := globalHistoryAction gate H x y
  intro j hj
  obtain ⟨i,hi,ha,he⟩ := (retained_iff_accepted_event W allowed coin proposal N j).1 hj
  let h := revealHistory W allowed coin proposal i
  have hlt : p+gate i<n := by have := hgate i hi; omega
  have hlen : h.coins.length=i := (revealed_lengths W allowed coin proposal i).1
  have hraw : h.proposals.length=rawCoinCount coin i := revealed_unfilled_coin_count W allowed coin proposal i ha.1
  have haccept : allowed h (proposal j)=true := by
    have H := ha.2.2
    change allowed h (proposal h.proposals.length)=true at H
    rwa [hraw,he] at H
  have hplan : p+gate h.coins.length<n := by rw [hlen]; exact hlt
  let q := replayPrefix valid s act (gate i) hlt.le
  let q' := replayPrefix valid s (globalHistoryAction gate h x y) (gate i) hlt.le
  have hq : q=q' := adaptive_state_frozen valid s gate hg W allowed coin proposal x y N i hi.le hlt.le
  let g := choose_gate_plan valid hlt q.property
  let g' := choose_gate_plan valid hlt q'.property
  have hgood : x (proposal j)∈g'.F ∧ y (proposal j)∈g'.G (x (proposal j)) := by
    unfold allowed adaptiveAllowed at haccept
    simp only [hplan, ↓reduceDIte, decide_eq_true_eq] at haccept
    dsimp only [g', q']
    have haux : ∀ (k : ℕ) (_hk : k = i) (hp : p + gate k < n),
        x (proposal j) ∈ (choose_gate_plan valid hp (replayPrefix valid s (globalHistoryAction gate h x y) (gate k) hp.le).property).F ∧
        y (proposal j) ∈ (choose_gate_plan valid hp (replayPrefix valid s (globalHistoryAction gate h x y) (gate k) hp.le).property).G (x (proposal j)) →
        x (proposal j) ∈ (choose_gate_plan valid hlt (replayPrefix valid s (globalHistoryAction gate h x y) (gate i) hlt.le).property).F ∧
        y (proposal j) ∈ (choose_gate_plan valid hlt (replayPrefix valid s (globalHistoryAction gate h x y) (gate i) hlt.le).property).G (x (proposal j)) := by
      rintro k rfl hp H; exact H
    exact haux h.coins.length hlen hplan haccept
  have hgood' : x (proposal j)∈g.F ∧ y (proposal j)∈g.G (x (proposal j)) := by
    unfold g
    rw [hq]
    exact hgood
  have hact : act (gate i)=some (x (proposal j),y (proposal j)) := by
    unfold act
    rw [globalHistoryAction_at gate hg,actual_history_action W allowed coin proposal x y N i hi,he]; simp only [ha, ↓reduceIte]
  exact replay_accepted_persists valid s act (gate i) M (x (proposal j)) (y (proposal j)) (hgate i hi) hcut hact hgood'.1 hgood'.2

lemma adaptive_replayed_parent {P : Route K} {n bound p : ℕ} (valid : P.Valid bound n) (s : Reach P p)
    (gate : ℕ → ℕ) (x y : A → ℕ) (h : RevealedHistory A) (H : p+gate h.coins.length<n)
    (D M : ℕ) (hM : D≤(s.val.filter fun a=>M≤a).card)
    (hcost : P.loss ⊤ (p+gate h.coins.length)<D) (a : ℕ) (ha : a∈s.val) (hpos : 0<a) (hle : a≤M) :
    let q := replayPrefix valid s (globalHistoryAction gate h x y) (gate h.coins.length) H.le
    let g := choose_gate_plan valid H q.property
    a∈LocalFlags.positive q.val (threshold g.a g.b g.z) := by
  let q := replayPrefix valid s (globalHistoryAction gate h x y) (gate h.coins.length) H.le
  have hsub : s.val⊆q.val := by
    exact replayPrefix_persists valid s (globalHistoryAction gate h x y) 0 (gate h.coins.length) (Nat.zero_le _) H.le
  have hMq := hM.trans (card_le_card (filter_subset_filter (fun a=>M≤a) hsub))
  exact actual_threshold_contains (choose_gate_plan valid H q.property) hcost hMq (hsub ha) hpos hle

theorem adaptive_rejection_mass {P : Route K} {n bound p : ℕ} (valid : P.Valid bound n) (s : Reach P p)
    {L R : Type} [Fintype L] [Fintype R] [MeasurableSpace L] [MeasurableSpace R]
    [MeasurableSingletonClass L] [MeasurableSingletonClass R]
    (gate : ℕ → ℕ) (x : L → ℕ) (y : R → ℕ) (w : L → ℝ) (v : R → ℝ)
    (hw : ∀ a, 0≤w a) (hm : ∑ a, w a=1) (hv : ∀ b, 0≤v b) (hvm : ∑ b, v b=1)
    (D M : ℕ) (hM : D≤(s.val.filter fun a=>M≤a).card)
    (hcost : ∀ i, p+gate i<n → P.loss ⊤ (p+gate i)<D)
    (hx : ∀ a, x a∈s.val ∧ 0<x a ∧ x a≤M) (hy : ∀ b, y b∈s.val ∧ 0<y b ∧ y b≤M)
    (C W s₀ : ℝ) (hC : 0≤C) (hW : 0<W) (hs₀ : 0≤s₀)
    (hsmall₁ : ∀ U, U.card<D → setMass w (fun a => (x a:ℤ)) U≤C*((U.card:ℝ)+s₀)/W)
    (hsmall₂ : ∀ U, U.card<D → setMass v (fun b => (y b:ℤ)) U≤C*((U.card:ℝ)+s₀)/W)
    (h : RevealedHistory (L×R)) :
    let x' := fun a : L×R => x a.1
    let y' := fun a : L×R => y a.2
    (lawPMF (prodWeight w v) (fun a => mul_nonneg (hw a.1) (hv a.2)) (prodWeight_total w v hm hvm)).toMeasure.real
      {a | adaptiveAllowed valid s gate x' y' h a=false} ≤
      C*(adaptiveCost valid s gate x' y' h+2*s₀)/W := by
  classical
  dsimp only
  let x' := fun a : L×R => x a.1
  let y' := fun a : L×R => y a.2
  by_cases H : p+gate h.coins.length<n
  · let q := replayPrefix valid s (globalHistoryAction gate h x' y') (gate h.coins.length) H.le
    let g := choose_gate_plan valid H q.property
    have Hc := hcost h.coins.length H
    have hpq := g.budget
    have hp : g.p<D := by omega
    have hq : g.q<D := by omega
    have hX (a : L) : x a∈LocalFlags.positive q.val (threshold g.a g.b g.z) :=
      adaptive_replayed_parent valid s gate x' y' h H D M hM Hc _ (hx a).1 (hx a).2.1 (hx a).2.2
    have hY (b : R) : y b∈LocalFlags.positive q.val (threshold g.a g.b g.z) :=
      adaptive_replayed_parent valid s gate x' y' h H D M hM Hc _ (hy b).1 (hy b).2.1 (hy b).2.2
    have he := actual_gate_rejection_mass g w x v y hw hm hv hvm hX hY C W s₀ hC hW
        (fun U hU => hsmall₁ U (hU.trans_lt hp)) (fun U hU => hsmall₂ U (hU.trans_lt hq))
    simp only [adaptiveAllowed,adaptiveCost,H,↓reduceDIte,decide_eq_false_iff_not]
    exact he
  · simp [adaptiveAllowed,adaptiveCost,H]; positivity

lemma adaptive_cost_bounds {P : Route K} {n bound p : ℕ} (valid : P.Valid bound n) (s : Reach P p)
    (gate : ℕ → ℕ) (x y : A → ℕ) (B : ℝ) (hB : 0≤B)
    (hfee : ∀ i, p+gate i<n → (P.loss ⊤ (p+gate i):ℝ)≤B)
    (h : RevealedHistory A) : adaptiveCost valid s gate x y h∈Set.Icc (0:ℝ) B := by
  classical
  unfold adaptiveCost
  split
  · rename_i H
    exact ⟨by positivity,(Nat.cast_le.mpr (Nat.sub_le _ _)).trans (hfee _ H)⟩
  · exact ⟨le_rfl,hB⟩
end
end MultiplicationBudget.RollingFourier
