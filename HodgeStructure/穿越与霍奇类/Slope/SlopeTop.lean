import SlopeExact

open Finset
open scoped Classical
noncomputable section
namespace PoleSequence

variable {d w : Seq} {v r μ : ℝ} {l n : ℕ} {S : Set ℕ}

variable {a b N : ℕ}

def NewHigh (d : Seq) (i : ℕ) := ∀ j, j < i → d j < d i

theorem strict (hr : 0 < r) (hn : Record d r n) : NewHigh d n := by
  intro j hj
  have h := hn.2 j hj
  have hl := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hj : (j:ℝ) < n) hr
  unfold tilted at h
  exact (Nat.cast_lt (α := ℝ)).mp (by linarith)

theorem top_record (hv : Ceiling d v) (hb : 0 < b) (he : v*b = a)
    (hn : Record d r n) (hrv : r < v) (i : ℕ) (hi : n ≤ i)
    (h : ∀ j ≥ n, deficit d a b i ≤ deficit d a b j) : Record d r i := by
  have ha (j : ℕ) (hj : n ≤ j) (hj' : j < i) : tilted d r j < tilted d r i := by
    have ht := (deficit_order hv hb he _ _).mp (h j hj)
    have hs := mul_pos (sub_pos.mpr hrv) (sub_pos.mpr (Nat.cast_lt.mpr hj' : (j:ℝ) < i))
    unfold tilted at *
    linarith
  have hh : tilted d r n ≤ tilted d r i := by
    rcases hi.eq_or_lt with e|e
    · exact (congrArg (tilted d r) e).le
    exact (ha _ le_rfl e).le
  refine ⟨hn.1.trans_le hh,?_⟩
  intro j hj
  rcases lt_or_ge j n with hjn|hjn
  · exact (hn.2 _ hjn).trans_le hh
  exact ha _ hjn hj

/-- A single integral deficit level eventually bounds every term and is
attained at a strict record in every interval of the indicated length. -/
theorem stable (hv : Ceiling d v) (hb : 0 < b) (he : v*b = a)
    (hr : 0 < r) (hrv : r < v) (hs : Advances d r v N l) :
    ∃ H n, (∀ j ≥ n, H ≤ deficit d a b j) ∧
      Often (fun j => deficit d a b j = H ∧ NewHigh d j) l n := by
  obtain ⟨p,hp,hrp⟩ := hv.record hr hrv N
  have h0 : ∃ h, ∃ j ≥ p, deficit d a b j = h := ⟨_,p,le_rfl,rfl⟩
  let H := Nat.find h0
  obtain ⟨n,hn,hh⟩ := Nat.find_spec h0
  have hl (j) (hj : p ≤ j) : H ≤ deficit d a b j :=
    Nat.find_min' h0 ⟨j,hj,rfl⟩
  let G := fun j => p ≤ j ∧ deficit d a b j = H
  have hg (j) (hj : G j) : Record d r j :=
    top_record hv hb he hrp hrv j hj.1 (fun i hi => hj.2.le.trans (hl _ hi))
  have ho : Often G l n := by
    refine intervals ⟨hn,hh⟩ ?_
    intro j hj
    obtain ⟨k,hk,hk',_,hc⟩ := hs j (hp.trans hj.1) (hg _ hj)
    have hpk := hj.1.trans hk.le
    have he' := (deficit_order hv hb he k j).mpr hc
    exact ⟨k,⟨hpk,le_antisymm (he'.trans hj.2.le) (hl _ hpk)⟩,hk,hk'⟩
  refine ⟨H,n,fun j hj => hl _ (hn.trans hj),?_⟩
  intro q hq
  obtain ⟨i,hi,h1,h2⟩ := ho _ hq
  exact ⟨i,⟨hi.2,strict hr (hg _ hi)⟩,h1,h2⟩

def Attains (d : Seq) (q j : ℕ) := j ≤ q ∧ ∀ i ≤ q, d i ≤ d j

theorem max_window {G : ℕ → Prop} (h : Often G l n)
    (hg : ∀ j, G j → NewHigh d j) {q j : ℕ} (hq : n ≤ q)
    (ha : Attains d q j) : q < j+l := by
  obtain ⟨i,hi,h1,h2⟩ := h _ hq
  have hij := le_of_not_gt (fun h' : j < i => (hg _ hi _ h').not_ge (ha.2 i h1))
  omega

theorem jump_units (hv : Ceiling d v) {i : ℕ} (hi : i < l)
    (he : v = jump w l i) : w l < w i ∧ v*((l-i:ℕ):ℝ) = ((w i-w l:ℕ):ℝ) := by
  have hpos := sub_pos.mpr (Nat.cast_lt.mpr hi : (i:ℝ)<l)
  have hh := (eq_div_iff hpos.ne').mp he
  have hs := mul_pos hv.pos hpos
  rw [hh, sub_pos, Nat.cast_lt] at hs
  exact ⟨hs,by rw [Nat.cast_sub hi.le,Nat.cast_sub hs.le,hh]⟩

end PoleSequence
end
