import RiverSign
import RiverMain

namespace FieldShape

theorem flip_test (p b k A B : ℤ) :
    test p 4 A B ↔ test p (-4) A (b*A-B+p^2*k) := by
  constructor
  · rintro ⟨m,hm,t,ht⟩
    exact ⟨m,hm,b*m+k-t,by linear_combination b*hm-ht⟩
  · rintro ⟨m,hm,t,ht⟩
    exact ⟨m,hm,b*m+k-t,by linear_combination b*hm-ht⟩

theorem before_test {p A B : ℤ} (h : -p^2 < A ∧ A < p^2) :
    test p 4 A B ↔ test p (-4) A B := by
  have hm : ∀ m, A=p^2*m → m=0 := by
    intro m e
    have h2 : 0 < p^2 := by nlinarith
    rcases lt_trichotomy m 0 with hn|hn|hn
    · have h0 : m ≤ -1 := by omega
      have := mul_le_mul_of_nonneg_left h0 h2.le
      rw [mul_neg_one] at this
      omega
    · exact hn
    · have h0 : 1 ≤ m := by omega
      have := mul_le_mul_of_nonneg_left h0 h2.le
      rw [mul_one] at this
      omega
  constructor <;> rintro ⟨m,e,hv⟩ <;> obtain rfl := hm m e <;>
    exact ⟨0,e,by simpa using hv⟩

theorem window {p : ℤ} (hp : 3 ≤ p) (ho : Odd p) :
    (∀ A B, -p^2 < A ∧ A < p^2 → (test p 4 A B ↔ test p (-4) A B)) ∧
    (∀ A B b k, test p 4 A B ↔ test p (-4) A (b*A-B+p^2*k)) ∧
    test p 4 (p^2-1+1) (4*p) ∧
    (∀ u v, (u=1 ∨ u= -1) → (v=1 ∨ v= -1) → ∀ i k, ¬ patch p u v i (i+4*p+p^2*k)) :=
  ⟨fun _ _ => before_test,fun _ _ _ _ => flip_test _ _ _ _ _,positive p,fun _ _ => signed_lower hp ho⟩

end FieldShape
