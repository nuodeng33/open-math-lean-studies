module

public import FixedXC.GuardBuckets
public import FixedXC.Buckets

/-! A linear threshold for any prescribed number of equally large
children. Every child uses the same test vector at its parent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Power

def splitFactor (r t : ℕ) := bucketFactor r (slots r t) (jump r * jump r)

theorem splitFactor_pos (r t : ℕ) : 0 < splitFactor r t :=
  bucketFactor_pos _ _ _

theorem split_guarded_at (r t m : ℕ) (hm : 0 < m) (n : ℕ)
    (hn : splitFactor r t * m ≤ n) (P : Fin n → Row r) :
    ∃ (e : (Fin t × Fin m) ↪ Fin n) (k : ℕ), k ≤ r ∧
      ∃ (U V : Fin t → Row k) (A : Fin t → Fin m → Row k),
        Guarded U V A (jump r : ℝ) ∧
        ∀ c : Row r, ∃ w : Row k, ∀ i x, eval (P (e (i,x))) c = eval (A i x) w := by
  have hd : (jump r : ℝ) * jump r ≤ ((jump r * jump r : ℕ) : ℝ) := by rw [Nat.cast_mul]
  obtain ⟨s,hs,e,A,hA,he⟩ := bucket_rows_at r (slots r t) hd m hm n hn P
  obtain ⟨J,U,V,hg⟩ := buffered_buckets t hs (jump_gt r) (⟨0,hm⟩ : Fin m) A hA
  let F : Grid t m → Grid (slots r t) m := fun x => (J x.1,x.2)
  have hf : Function.Injective F := by
    intro x y hxy
    have hl := congrArg Prod.fst hxy
    have hr := congrArg Prod.snd hxy
    exact Prod.ext (J.injective hl) hr
  refine ⟨(⟨F,hf⟩ : Grid t m ↪ Grid (slots r t) m).trans e,s,hs,U,V,
    fun i x => A (J i) x,hg,fun c => ?_⟩
  obtain ⟨w,hw⟩ := he c
  exact ⟨w,fun i x => hw (J i) x⟩

/-- The multiplier is independent of the requested child size. The same
transformed test on all children is essential for subtracting one packet. -/
theorem split_guarded (r t : ℕ) :
    ∃ D > 0, ∀ m > 0, ∀ n ≥ D*m, ∀ P : Fin n → Row r,
      ∃ (e : (Fin t × Fin m) ↪ Fin n) (k : ℕ), k ≤ r ∧
        ∃ (U V : Fin t → Row k) (A : Fin t → Fin m → Row k),
          Guarded U V A (jump r : ℝ) ∧
          ∀ c : Row r, ∃ w : Row k, ∀ i x, eval (P (e (i,x))) c = eval (A i x) w :=
  ⟨splitFactor r t,splitFactor_pos _ _,split_guarded_at r t⟩

end FixedXC.Power
