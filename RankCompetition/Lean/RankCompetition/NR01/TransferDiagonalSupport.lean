module

public import RankCompetition.NR01.TransferDiagonalAngles
public import RankCompetition.NR01.TransferDiagonalCount

/-! A nonnegative product below the slack matrix can attain
equality only on a noncrossing family of positive positions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Diagonals

variable {n : ℕ}

def lowerSite (p : Fin n × Fin n) := min (2*p.1.val+1) (2*p.2.val)
def upperSite (p : Fin n × Fin n) := max (2*p.1.val+1) (2*p.2.val)

def tight (u v : Fin n → ℝ) :=
  univ.filter fun p : Fin n × Fin n => 0 < slack n p.1 p.2 ∧ u p.1 * v p.2 = slack n p.1 p.2

lemma unique_site {p q : Fin n × Fin n} (hl : lowerSite p = lowerSite q)
    (hr : upperSite p = upperSite q) : p = q := by
  unfold lowerSite upperSite at *
  exact Prod.ext (by omega) (by omega)

lemma interlace {p q : Fin n × Fin n} (h₁ : lowerSite p < lowerSite q)
    (h₂ : lowerSite q < upperSite p) (h₃ : upperSite p < upperSite q)
    (ha : p.1 ≠ p.2) (hb : q.1 ≠ q.2) (hc : p.1 ≠ q.2) (hd : q.1 ≠ p.2) :
    Cross p.1 q.1 p.2 q.2 ∨ Cross q.1 p.1 q.2 p.2 := by
  have ht (v : Fin n × Fin n) : v.1 < v.2 →
      lowerSite v = 2*v.1.val+1 ∧ upperSite v = 2*v.2.val := by
    intro h
    exact ⟨min_eq_left (by omega),max_eq_right (by omega)⟩
  have hu (v : Fin n × Fin n) : v.2 < v.1 →
      lowerSite v = 2*v.2.val ∧ upperSite v = 2*v.1.val+1 := by
    intro h
    exact ⟨min_eq_right (by omega),max_eq_left (by omega)⟩
  rcases lt_or_gt_of_ne ha with hp|hp
  · obtain ⟨hp₁,hp₂⟩ := ht _ hp
    rcases lt_or_gt_of_ne hb with hq|hq
    · obtain ⟨hq₁,hq₂⟩ := ht _ hq
      exact .inl (.inl ⟨by omega,by omega,by omega⟩)
    obtain ⟨hq₁,hq₂⟩ := hu _ hq
    exact .inl (.inr (.inr (.inl ⟨by omega,by omega,by omega⟩)))
  obtain ⟨hp₁,hp₂⟩ := hu _ hp
  rcases lt_or_gt_of_ne hb with hq|hq
  · obtain ⟨hq₁,hq₂⟩ := ht _ hq
    exact .inr (.inr (.inr (.inr ⟨by omega,by omega,by omega⟩)))
  obtain ⟨hq₁,hq₂⟩ := hu _ hq
  exact .inl (.inr (.inl ⟨by omega,by omega,by omega⟩))

variable {u v : Fin n → ℝ} {p q : Fin n × Fin n}

lemma noncross (hn : 3 ≤ n) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hs : ∀ i j, u i * v j ≤ slack n i j)
    (hp : p ∈ tight u v) (hq : q ∈ tight u v)
    (h₁ : lowerSite p < lowerSite q) (h₂ : lowerSite q < upperSite p) :
    upperSite q ≤ upperSite p := by
  obtain ⟨hp,he⟩ := (mem_filter.mp hp).2
  obtain ⟨hq,hf⟩ := (mem_filter.mp hq).2
  have hu₁ := pos_of_mul_pos_left (hp.trans_eq he.symm) (hv _)
  have hu₂ := pos_of_mul_pos_left (hq.trans_eq hf.symm) (hv _)
  have hv₁ := pos_of_mul_pos_right (hp.trans_eq he.symm) (hu _)
  have hv₂ := pos_of_mul_pos_right (hq.trans_eq hf.symm) (hu _)
  have hz (i j : Fin n) (h : 0 < slack n i j) : i ≠ j := by
    intro h'
    exact h.ne' ((zero_iff hn i j).mpr (Or.inl (congrArg Fin.val h')))
  have h₃ := hs p.1 q.2
  have h₄ := hs q.1 p.2
  have h₅ := mul_pos hu₁ hv₂
  have h₆ := mul_pos hu₂ hv₁
  have hh : slack n p.1 p.2 * slack n q.1 q.2 ≤
      slack n p.1 q.2 * slack n q.1 p.2 := by
    rw [← he,← hf]
    apply le_trans _ (mul_le_mul h₃ h₄ h₆.le (h₅.le.trans h₃))
    exact le_of_eq (by ring)
  by_contra! h
  rcases interlace h₁ h₂ h (hz _ _ hp) (hz _ _ hq) (hz _ _ (h₅.trans_le h₃))
      (hz _ _ (h₆.trans_le h₄)) with h|h
  · exact hh.not_gt (crossing _ _ _ _ hp hq h)
  rw [mul_comm,mul_comm (slack n p.1 q.2)] at hh
  exact hh.not_gt (crossing _ _ _ _ hq hp h)

theorem tight_bound (hn : 3 ≤ n) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hs : ∀ i j, u i * v j ≤ slack n i j) : (tight u v).card + 2 ≤ n := by
  have hoff (p) (hp : p ∈ tight u v) : ¬incident p.1 p.2 :=
    fun he => (mem_filter.mp hp).2.1.ne' ((zero_iff hn _ _).mpr he)
  have h : Family (tight u v) lowerSite upperSite (2*n-1) := by
    constructor
    · intro p hp
      have hh := hoff p hp
      unfold incident lowerSite upperSite at *
      omega
    · intro p _
      unfold lowerSite upperSite
      omega
    · intro p _
      unfold upperSite
      omega
    · exact fun _ _ _ _ => unique_site
    exact fun _ hp _ hq => noncross hn hu hv hs hp hq
  have hc := h.internal (by omega) (by omega) (fun p hp => by
    have hh := hoff p hp
    unfold lowerSite upperSite incident at *
    omega)
  omega

end RankCompetition.NR01.Transfer.Diagonals
