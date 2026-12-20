module

public import TheoremOne

@[expose] public section

/-! Strict finite test underlying the computability corollary. Success can
be recognized from a positive probe alone: even a recruitment certificate
eventually leads to such a step. Failure is certified by strict train death
and either a negative probe or an all-off probe. -/
noncomputable section
open Filter MeasureTheory Set
open scoped NNReal
namespace MAIS.CoinLine
variable {m L : ℕ} {v : ℝ≥0} {η : ℝ} {S : Net m}

def reject (L : ℕ) (S : Net m) : Prop :=
  (∀ j (i : Fin L), z (S j).2 i < 0) ∧
  (f S (probe L) < 0 ∨ ∀ j, gate (S j).2 (probe L) < 0)

def result (L : ℕ) (b : Bool) (S : Net m) : Prop :=
  if b then 0 < f S (probe L) else reject L S

def outcome (m L : ℕ) (η : ℝ) (b : Bool) : Set (Net m) :=
  if b then ⋃ n, success m L η n else (⋃ n, success m L η n)ᶜ

theorem outcome_measurable (m L : ℕ) (η : ℝ) (b : Bool) :
    MeasurableSet (outcome m L η b) := by
  have h := MeasurableSet.iUnion (success_measurable m L η)
  cases b
  · exact h.compl
  · exact h

theorem reject_no_success (hη : 0 < η) {k : ℕ} (hr : reject L (run L η S k)) :
    S ∉ ⋃ n, success m L η n := by
  intro hs
  obtain ⟨n,hn⟩ := mem_iUnion.mp hs
  have hT := run_traj L η S
  have hd : dead L (run L η S k) := fun j i => (hr.1 j i).le
  have hp : 0 < f (run L η S (k+n)) (probe L) :=
    lt_of_lt_of_le hn (hT.probe_mono hη.le (Nat.le_add_left n k))
  rw [hT.dead_freezes hd] at hp
  rcases hr.2 with hl|hl
  · exact hp.not_ge hl.le
  · apply hp.not_ge
    exact Finset.sum_nonpos fun j _ => by simp [term,max_eq_right (hl j).le]

theorem result_sound (hη : 0 < η) {n : ℕ} {b : Bool}
    (hr : result L b (run L η S n)) : S ∈ outcome m L η b := by
  cases b
  · exact reject_no_success (k := n) hη hr
  · exact mem_iUnion.mpr ⟨n,hr⟩

theorem strict_finite_test (m L : ℕ) (hv : v ≠ 0) (hη : 0 < η) :
    ∀ᵐ S ∂Mixed.initial m v,
      (∀ n j (i : Fin L), z (run L η S n j).2 i ≠ 0) ∧
      ∀ b, S ∈ outcome m L η b → ∃ n, result L b (run L η S n) := by
  filter_upwards [finite_no_ties m L 0 η hv, theorem_one m L v hη] with S hc hd
  have hz (n) (j : Fin m) (i : Fin L) : z (run L η S n j).2 i ≠ 0 :=
    ((hc n).1 i).1 j |>.2.2.2.2
  refine ⟨hz,?_⟩
  rintro (_ | _) hs
  · change S ∉ ⋃ n, success m L η n at hs
    rcases hd with ⟨_,_,ht⟩|⟨⟨k,hk,_⟩,_⟩
    · obtain ⟨n,hn⟩ := (ht.eventually (eventually_gt_atTop (0 : ℝ))).exists
      exact (hs (mem_iUnion.mpr ⟨n,hn⟩)).elim
    · refine ⟨k,show reject L (run L η S k) from ⟨fun j i => lt_of_le_of_ne (hk j i)
        (hz k j i),?_⟩⟩
      have hle : f (run L η S k) (probe L) ≤ 0 :=
        not_lt.mp (fun hp => hs (mem_iUnion.mpr ⟨k,hp⟩))
      exact hle.lt_or_eq.imp_right (hc k).2.1.2
  · exact mem_iUnion.mp hs

#print axioms strict_finite_test
end MAIS.CoinLine
