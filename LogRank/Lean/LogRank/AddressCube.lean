module

public import LogRank.AddressCuts

/-! Realization of every binary labeling of t cuts realizes the
entire substitution orbit of a function sensitive at all t inputs.
This argument uses the gate on unions of the trigger sets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Address

open Finset Orbit
variable {X I Q : Type} [Fintype I] [DecidableEq I] [DecidableEq Q]
    {a : X → I → Q} {f : Finset I → Bool} {g : X → X → Bool}
    {m n d r t : ℕ}

def Free (c : Fin t → Cut a f) : Prop :=
  ∃ v : Cube t → X, ∀ z i, InSide (c i) (v z) (z i)

def unionWord (c : Fin t → Cut a f) (z : Cube t) : Finset I :=
  univ.filter fun j => ∃ i, j ∈ (c i).H ∧ z i = true

def probe (c : Fin t → Cut a f) (u : Local t) : Lookup I Q :=
  fun j y => decide (∃ i b, j ∈ (c i).H ∧ y = a ((c i).p b) j ∧ u i b = true)

omit [Fintype I] [DecidableEq I] [DecidableEq Q] in
theorem different (c : Cut a f) {i : I} (hi : i ∈ c.H)
    {b e : Bool} (h : a (c.p b) i = a (c.p e) i) : b = e := by
  have := c.apart i hi
  cases b <;> cases e <;> simp_all

theorem probe_hits (c : Fin t → Cut a f) (z : Cube t) {x : X}
    (hx : ∀ i, InSide (c i) x (z i)) (u : Local t) :
    active a x (probe c u) = unionWord c (fun i => u i (z i)) := by
  ext j
  simp only [active,mem_filter,mem_univ,true_and,probe,decide_eq_true_eq,unionWord]
  constructor
  · rintro ⟨i,b,hj,he,hu⟩
    have ht : z i = b := different _ hj ((hx i j hj).symm.trans he)
    exact ⟨i,hj,ht.symm ▸ hu⟩
  rintro ⟨i,hj,hu⟩
  exact ⟨i,z i,hj,hx i j hj,hu⟩

def response (c : Fin t → Cut a f) (z : Cube t) : ℝ :=
  if f (unionWord c z) then 1 else 0

omit [DecidableEq Q] in
theorem response_base (c : Fin t → Cut a f) (hf : f ∅ = true) :
    response c (base t) = 1 := by
  have he : unionWord c (base t) = ∅ := by ext; simp [unionWord,base]
  simp [response,he,hf]

omit [DecidableEq Q] in
theorem response_flip (c : Fin t → Cut a f) (i : Fin t) :
    response c (toggle i) = 0 := by
  have he : unionWord c (toggle i) = (c i).H := by ext; simp [unionWord,toggle]
  simp [response,he,(c i).trigger.1]

theorem Free.rank [Fintype X] [Fintype Q] {c : Fin t → Cut a f} (h : Free c) :
    (orbit (response c)).rank ≤ (bitMatrix (full f a)).rank := by
  obtain ⟨v,hv⟩ := h
  have he : orbit (response c) =
      (bitMatrix (full f a)).transpose.submatrix (probe c) v := by
    ext u z
    change response c (fun i => u i (z i)) = if f (active a (v z) (probe c u)) then 1 else 0
    rw [probe_hits _ _ (hv z)]
    rfl
  rw [he]
  exact (Matrix.rank_submatrix_le _ _ _).trans_eq (Matrix.rank_transpose _)

theorem Free.bound [Fintype X] [Fintype Q] {c : Fin t → Cut a f} (h : Free c)
    (hf : f ∅ = true) :
    t ≤ height (bitMatrix (full f a)).rank ^ 2 := by
  have hp (z : Cube t) : response c z ∈ Set.Icc (0:ℝ) 1 := by
    unfold response
    split <;> norm_num
  exact sensitivity_rank hp (response_base c hf) (response_flip c) (h.rank.trans_lt
    ((lt_two_height _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))))

end LogRank.Address
