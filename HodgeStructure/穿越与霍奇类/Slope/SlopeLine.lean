import SlopeTop

open Finset
open scoped Classical
noncomputable section
namespace PoleSequence

variable {d w : Seq} {v r μ : ℝ} {l n : ℕ} {S : Set ℕ}

variable {a b H : ℕ}

theorem weighted_cap (hv : Ceiling d v) (he : v*b = a) (i : ℕ) :
    b*d i ≤ a*i := by
  have ht := mul_le_mul_of_nonneg_left (hv.cap i) (Nat.cast_nonneg (α := ℝ) b)
  have hh : (b:ℝ)*d i ≤ (a:ℝ)*i := by rw [← he]; linarith
  exact_mod_cast hh

/-- Integer formulation of the straight line, including all ties
for the maximum on a prefix. -/
def Line (d : Seq) (a b H l n : ℕ) : Prop :=
  (∀ j ≥ n, b*d j + H ≤ a*j) ∧
  Often (fun i => b*d i + H = a*i ∧ NewHigh d i) l n ∧
  (∀ q ≥ n+l, ∀ j, Attains d q j →
    q < j+l ∧ b*d j + H ≤ a*q ∧ a*q ≤ b*d j + H + a*(l-1))

theorem line_of_stable (hv : Ceiling d v) (he : v*b = a)
    (ht : ∀ j ≥ n, H ≤ deficit d a b j)
    (ho : Often (fun j => deficit d a b j = H ∧ NewHigh d j) l n) :
    Line d a b H l n := by
  have h₁ (j) (hj : n ≤ j) : b*d j + H ≤ a*j := by
    have h := ht j hj
    have := weighted_cap hv he j
    unfold deficit at h
    omega
  have h₂ : Often (fun j => b*d j + H = a*j ∧ NewHigh d j) l n := by
    intro q hq
    obtain ⟨i,⟨hh,hi⟩,hi',hi''⟩ := ho q hq
    have := weighted_cap hv he i
    unfold deficit at hh
    exact ⟨i,⟨by omega,hi⟩,hi',hi''⟩
  refine ⟨h₁,h₂,?_⟩
  intro q hq j hj
  have hl := max_window (d := d) h₂ (fun _ h => h.2) (show n ≤ q by omega) hj
  refine ⟨hl,(h₁ j (by omega)).trans (Nat.mul_le_mul_left _ hj.1),?_⟩
  obtain ⟨i,⟨hi,_⟩,hi',hi''⟩ := h₂ q (by omega)
  have ha := Nat.mul_le_mul_left a (show q ≤ i+(l-1) by omega)
  rw [Nat.mul_add,← hi] at ha
  exact ha.trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left b (hj.2 i hi')) _) _)

/-- All inputs are properties of the coefficient pole sequence
and of a recurrence, not a preselected rational slope. -/
theorem rigid (hz : d 0 = 0) (hd : ∃ B : ℝ, ∀ n, (d n:ℝ) ≤ B*n)
    (hp : ∃ n, 0 < d n) (hi : ∀ n : ℕ, 0 < d n → ∃ m : ℕ, d n*m < d m*n)
    (hS : S.Nonempty) (hb : Balance d w S) :
    let v := sSup (rates d)
    ∃ l ∈ S, ∃ i ∈ S, i < l ∧ w l < w i ∧
      v = jump w l i ∧ level w v l = level w v i ∧
      (∀ x ∈ S, level w v l ≤ level w v x) ∧
      ∃ H n, 0 < H ∧ Line d (w i-w l) (l-i) H l n := by
  let v := sSup (rates d)
  have hv : Ceiling d v := ceiling_exists hz hd hp hi
  obtain ⟨l,hl,i,his,hil,he,hlv,hm,r,hr,hrv,N,hs⟩ := exact_slope hv hS hb
  obtain ⟨hw,hj⟩ := jump_units hv hil he
  have hc := Nat.sub_pos_of_lt hil
  obtain ⟨H,n,hh,ho⟩ := stable hv hc hj hr hrv hs
  have ht := line_of_stable hv hj hh ho
  refine ⟨l,hl,i,his,hil,hw,he,hlv,hm,H,n,?_,ht⟩
  obtain ⟨k,⟨hk,hk'⟩,_,hkn⟩ := ht.2.1 (n+l) (by omega)
  by_contra! h0
  have hk0 := hk' 0 (by omega)
  obtain ⟨m,hm'⟩ := hi k (by omega)
  have hm0 := weighted_cap hv hj m
  have hgt := Nat.mul_lt_mul_of_pos_left hm' hc
  have hke : (l-i)*d k = (w i-w l)*k := by omega
  rw [← Nat.mul_assoc, hke,← Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm k m,
    ← Nat.mul_assoc] at hgt
  exact hgt.not_ge (Nat.mul_le_mul_right k hm0)

end PoleSequence
end
