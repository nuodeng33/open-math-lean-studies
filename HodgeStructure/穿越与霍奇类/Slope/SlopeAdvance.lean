import SlopeShift

open Finset
open scoped Classical
noncomputable section
namespace PoleSequence

variable {d w : Seq} {v r μ : ℝ} {l n : ℕ} {S : Set ℕ}

theorem forward (hn : Record d r n)
    (h : ∃ i ∈ S, i ≠ l ∧ i ≤ n+l ∧ d n + w i ≤ d (n+l-i) + w l)
    (hle : ∀ i ∈ S, l < i → level w r l ≤ level w r i) :
    ∃ i ∈ S, i < l ∧ d n + w i ≤ d (n+l-i) + w l := by
  obtain ⟨i,hi,he,hb,hc⟩ := h
  refine ⟨i,hi,?_,hc⟩
  by_contra! h'
  have hli : l < i := lt_of_le_of_ne h' he.symm
  have ha := hn.2 (n+l-i) (by omega)
  have hh := hle i hi hli
  have hg : (d n:ℝ) + w i ≤ d (n+l-i) + (w l:ℝ) := by exact_mod_cast hc
  unfold tilted at ha
  unfold level at hh
  rw [Nat.cast_sub hb,Nat.cast_add] at ha
  linarith

/-- A successful future coefficient gives a new strict record before
or at that index, without any loss in the lower slope. -/
theorem advance_record (hn : Record d r n) (hr : r < μ) {a : ℕ} (ha : n < a)
    (hs : tilted d μ n ≤ tilted d μ a) :
    ∃ m, n < m ∧ m ≤ a ∧ Record d r m ∧ tilted d μ n ≤ tilted d μ m := by
  have h : tilted d r n < tilted d r a := by
    have ht := mul_pos (sub_pos.mpr hr) (sub_pos.mpr (Nat.cast_lt.mpr ha : (n:ℝ) < a))
    unfold tilted at *
    linarith
  have he : ∃ i : ℕ, tilted d r a ≤ tilted d r i := ⟨a,le_rfl⟩
  let m := Nat.find he
  have hm : tilted d r a ≤ tilted d r m := Nat.find_spec he
  have hj : m ≤ a := Nat.find_min' he le_rfl
  have hh : n < m := by
    rcases lt_trichotomy m n with hmn|hmn|hmn
    · exact False.elim (hm.not_gt ((hn.2 _ hmn).trans h))
    · exact False.elim (hm.not_gt (hmn.symm ▸ h))
    · exact hmn
  refine ⟨m,hh,hj,⟨(hn.1.trans h).trans_le hm,?_⟩,?_⟩
  · exact fun j hj' => (lt_of_not_ge (Nat.find_min he hj')).trans_le hm
  have ht := mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr
    (Nat.cast_le.mpr hj : (m:ℝ) ≤ a))
  unfold tilted at *
  linarith

def jump (w : Seq) (l i : ℕ) : ℝ :=
  ((w i:ℝ) - w l) / ((l:ℝ) - i)

def Advances (d : Seq) (r μ : ℝ) (N l : ℕ) : Prop :=
  ∀ n ≥ N, Record d r n → ∃ m, n < m ∧ m ≤ n+l ∧ Record d r m ∧
    tilted d μ n ≤ tilted d μ m

theorem build_slope (hv : Ceiling d v) (hS : S.Nonempty) (hb : Balance d w S) :
    ∃ l ∈ S, ∃ i ∈ S, i < l ∧ v ≤ jump w l i ∧
      (∀ a ∈ S, level w v l ≤ level w v a) ∧
      ∃ r : ℝ, 0 < r ∧ r < v ∧ ∃ N, Advances d r (jump w l i) N l := by
  obtain ⟨l,hl,r,hr,hrv,hmin,hfor⟩ := last_min w hv.pos hS
  obtain ⟨N,hN⟩ := hb l hl
  have pick (n : ℕ) (hn : N ≤ n) (ha : Record d r n) :
      ∃ i ∈ S, i < l ∧ d n + w i ≤ d (n+l-i) + w l := by
    have h1 := ha.1
    have h2 := mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) n)
    unfold tilted at h1
    exact forward ha (hN n hn ((Nat.cast_pos (α := ℝ)).mp (by linarith))) hfor
  obtain ⟨m,hm,ha⟩ := hv.record hr hrv N
  obtain ⟨i,hi,hil,_⟩ := pick m hm ha
  let s := (range l).filter (· ∈ S)
  obtain ⟨a,ha',hm'⟩ := s.exists_min_image (jump w l) ⟨i,mem_filter.mpr ⟨mem_range.mpr hil,hi⟩⟩
  obtain ⟨hal,has⟩ := mem_filter.mp ha'
  have ha1 := mem_range.mp hal
  have hva : v ≤ jump w l a := by
    rw [jump,le_div_iff₀ (sub_pos.mpr (Nat.cast_lt.mpr ha1))]
    have h := hmin _ has
    unfold level at h
    linarith
  refine ⟨l,hl,a,has,ha1,hva,hmin,r,hr,hrv,N,?_⟩
  intro n hn he
  obtain ⟨i,hi,hil,hh⟩ := pick n hn he
  have hsl := hm' i (mem_filter.mpr ⟨mem_range.mpr hil,hi⟩)
  have hd := (le_div_iff₀ (sub_pos.mpr (Nat.cast_lt.mpr hil : (i:ℝ)<l))).mp hsl
  have hreal : (d n:ℝ)+w i ≤ (d (n+l-i):ℝ)+w l := by exact_mod_cast hh
  have hgo : tilted d (jump w l a) n ≤ tilted d (jump w l a) (n+l-i) := by
    unfold tilted
    rw [Nat.cast_sub (by omega : i ≤ n+l),Nat.cast_add]
    linarith
  obtain ⟨j,hj,hj',hs,hp⟩ :=
    advance_record he (hrv.trans_le hva) (by omega : n < n+l-i) hgo
  exact ⟨j,hj,by omega,hs,hp⟩

end PoleSequence
end
