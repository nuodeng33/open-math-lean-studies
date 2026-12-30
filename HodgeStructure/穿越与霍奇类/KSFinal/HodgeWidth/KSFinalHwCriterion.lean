import KSFinalHwClear

namespace KSFinal
namespace HodgeWidth

variable {ι : Type*} {S : Set (Vec ι)}

theorem average_step (n : ℕ) (x s : Vec ι) (h : 0 < n) :
    average (n+1) (s+x) =
      (1 / ((n:ℚ)+1)) • lift s + ((n:ℚ) / ((n:ℚ)+1)) • average n x := by
  funext i
  simp [average,lift]
  field_simp

theorem Word.in_P {n : ℕ} {x : Vec ι} (r : Word S n x) (h : 0 < n) :
    average n x ∈ P S := by
  induction r with
  | nil => omega
  | @step n x s hs hw ih =>
    have u : lift s ∈ P S := subset_convexHull ℚ _ ⟨s,hs,rfl⟩
    by_cases pos : 0 < n
    · rw [average_step _ _ _ pos]
      refine convex_convexHull ℚ _ u (ih pos) (by positivity) (by positivity) ?_
      field_simp
      ring
    have z : n = 0 := by omega
    subst n
    cases hw
    have e : average 1 (s+0) = lift s := by funext i; simp [average,lift]
    rwa [e]

theorem of_exact (sig : Signs S) (p : Paired S) (e : Exact S) : P S = Q S := by
  refine Set.Subset.antisymm (inside sig) ?_
  intro q hq
  obtain ⟨n,x,pos,r,h,a⟩ := clear_point p hq
  rw [← a]
  exact (e n x r h).in_P pos

theorem criterion (sig : Signs S) (p : Paired S) : Exact S ↔ P S = Q S :=
  ⟨of_exact sig p, of_equality sig p⟩

theorem average_scale (n k : ℕ) (x : Vec ι) (p : 0 < k) :
    average (k*n) (k • x) = average n x := by
  funext i
  have h : (k:ℚ) ≠ 0 := by positivity
  simp [average, mul_div_mul_left _ _ h]

theorem Fits.scale {n : ℕ} {x : Vec ι} (h : Fits n x) (k : ℕ) :
    Fits (k*n) (k • x) := by
  induction k with
  | zero => intro i; simp
  | succ k ih =>
    intro i
    obtain ⟨a,b,c⟩ := h i
    obtain ⟨d,e,f⟩ := ih i
    rw [Nat.succ_mul,succ_nsmul,Pi.add_apply]
    omega

theorem persistent_gap (sig : Signs S) (p : Paired S) (ne : P S ≠ Q S) :
    ∃ (n : ℕ) (x : Vec ι), 0 < n ∧ Reach S x ∧ Fits n x ∧
      ∀ k : ℕ, 0 < k → Reach S (k • x) ∧ Fits (k*n) (k • x) ∧
        ¬ Word S (k*n) (k • x) := by
  obtain ⟨q,hq,no⟩ : ∃ q ∈ Q S, q ∉ P S := by
    by_contra! bad
    exact ne (Set.Subset.antisymm (inside sig) bad)
  obtain ⟨n,x,pos,r,h,a⟩ := clear_point p hq
  refine ⟨n,x,pos,r,h,fun k hk => ⟨r.times k,h.scale k,?_⟩⟩
  intro v
  have t := v.in_P (Nat.mul_pos hk pos)
  rw [average_scale n k x hk,a] at t
  exact no t

end HodgeWidth
end KSFinal
