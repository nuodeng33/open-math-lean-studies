import SixBands

namespace SixStep

variable {R : Type*} [CommRing R] {n i : ℕ} {A D H : Block R n}

theorem group_lt (hi : 0<i) {s r : ℕ} (h : s+i≤r) :
    s/i < r/i := by
  have h' : (s+i)/i≤r/i := Nat.div_le_div_right h
  rw [Nat.add_div_right _ hi] at h'
  exact h'

theorem group_six (hi : 0<i) (hn : n≤6*i) (r : Fin n) : r.val/i<6 := by
  exact (Nat.div_lt_iff_lt_mul hi).mpr (r.isLt.trans_le hn)

def strict (A : Block R n) (i : ℕ) : Prop :=
  ∀ r s : Fin n, s.val/i ≤ r.val/i → A r s=0

def keeps (H : Block R n) (i : ℕ) : Prop :=
  ∀ r s : Fin n, s.val/i < r.val/i → H r s=0

theorem strict_group (hi : 0<i) (ha : Low A i) : strict A i := by
  intro r s h
  exact ha _ _ (lt_of_not_ge (fun g => not_le_of_gt (group_lt hi g) h))

theorem group_drop (hi : 0<i) (ha : Low A 1) (hd : Low (D*A-A*D) 1)
    (hn : n≤6*i)
    (hg : ∀ B : Block R n, (∀ r : Fin n,r.val/i<6) → strict B i →
           ∃ H : Block R n, keeps H i ∧ H*B-B*H=B) :
    Matrix.trace (A^i*D)=0 := by
  obtain ⟨H,hk,he⟩ := hg _ (group_six hi hn) (strict_group hi (low_pow ha i))
  exact lower ha hd (fun r s h => hk r s (group_lt hi h)) he

end SixStep
