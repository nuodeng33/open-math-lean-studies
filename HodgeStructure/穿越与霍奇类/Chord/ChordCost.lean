import ChordRead

namespace CycleRead
open Polynomial Finset
noncomputable section

variable {m h d : ℕ} {c : ℤ}

theorem cosets (hm : 0 < m) (ho : Odd h) (hd : m^d ∣ h) (h1 : 0 < d)
    {U V : Row d} (hu : balanced m h c U) (hv : balanced m h c V) :
    U-V ∈ build m h d c ↔ (m : ℤ) ∣ (U none).eval (-1) - (V none).eval (-1) := by
  rw [exact_screen hm ho hd h1 (subtract hu hv),zeroRead,Pi.sub_apply,eval_sub]

theorem every_residue (m h d : ℕ) (c b : ℤ) :
    ∃ T : Row d, balanced m h c T ∧ (T none).eval (-1) = b :=
  ⟨flat d (C b),constant_ok m h d c _,eval_C⟩

theorem distinguish (hm : 1 < m) (ho : Odd h) (hd : m^d ∣ h) (h1 : 0 < d)
    (c : ℤ) : balanced m h c (flat d 1) ∧ flat d 1 ∉ build m h d c := by
  have ha := constant_ok m h d c 1
  refine ⟨ha,fun h => ?_⟩
  have hx := (exact_screen (lt_trans Nat.zero_lt_one hm) ho hd h1 ha).mp h
  rw [zeroRead,flat,eval_one,Int.natCast_dvd] at hx
  exact (not_le_of_gt hm) (Nat.le_of_dvd Nat.one_pos hx)

theorem classify (hm : 1 < m) (ho : Odd h) (hd : m^d ∣ h) (h1 : 0 < d)
    (c : ℤ) :
    (balanced m h c (flat d 1) ∧ flat d 1 ∉ build m h d c) ∧
    (∀ b : ℤ, ∃ U : Row d, balanced m h c U ∧ (U none).eval (-1) = b) ∧
    (∀ U V : Row d, balanced m h c U → balanced m h c V →
      (U-V ∈ build m h d c ↔ (m : ℤ) ∣ (U none).eval (-1)-(V none).eval (-1))) ∧
    (∀ U : Row d, balanced m h c U → zeroRead m U →
      ∃ P Q R : Row d, small m h c P ∧ small m h c Q ∧ small m h c R ∧ U = P+Q+R) :=
  ⟨distinguish hm ho hd h1 c, every_residue m h d c,
   fun _ _ => cosets (lt_trans Nat.zero_lt_one hm) ho hd h1, fun _ => three h1⟩

end
end CycleRead
