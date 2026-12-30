import KSFinalAsMirror

namespace KSFinal
namespace AnySource

open HodgeWidth UniversalSource

variable {ι : Type*} {S : Set (Vec ι)} {x : Vec ι}

theorem span_iff (p : Paired S) :
    Known S (lift x) ↔ ∃ d : ℕ, 0 < d ∧ Reach S (d • x) := by
  constructor
  · intro h
    obtain ⟨d,y,hd,r,e⟩ := clear_span p h
    have f : y = d • x := by
      funext i
      have ei := e i
      rw [Pi.smul_apply,nsmul_eq_mul]
      unfold lift at ei
      exact_mod_cast ei
    exact ⟨d,hd,f ▸ r⟩
  rintro ⟨d,hd,_,w⟩
  have h : lift x = (d:ℚ)⁻¹ • lift (d • x) := by
    funext i
    rw [Pi.smul_apply,lift,lift,Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,
      smul_eq_mul,inv_mul_cancel_left₀ (show (d:ℚ) ≠ 0 by positivity)]
  rw [h]
  exact (Submodule.span ℚ (lift '' S)).smul_mem _ w.known

theorem divides (p : Paired S) (h : Known S (lift x)) :
    ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ, Reach S (k • x) ↔ d ∣ k := by
  classical
  have ex := (span_iff p).mp h
  let d := Nat.find ex
  have pos : 0 < d := (Nat.find_spec ex).1
  have rd : Reach S (d • x) := (Nat.find_spec ex).2
  refine ⟨d,pos,fun k => ⟨?_,?_⟩⟩
  · intro r
    have m := r.plus ((rd.times (k/d)).neg p)
    rw [smul_smul,Nat.mul_comm (k/d)] at m
    nth_rw 1 [← Nat.mod_add_div k d] at m
    rw [add_smul,add_neg_cancel_right] at m
    apply Nat.dvd_of_mod_eq_zero
    by_contra ne
    have le : d ≤ k%d := Nat.find_min' ex ⟨Nat.pos_of_ne_zero ne,m⟩
    exact (not_le_of_gt (Nat.mod_lt _ pos)) le
  rintro ⟨l,rfl⟩
  rw [Nat.mul_comm,mul_smul]
  exact rd.times l

/-- A single denominator works on the entire generated lattice. -/
theorem common_denominator {X : Set (Vec ι)} (p : Paired S) (h : X.Finite)
    (g : ∀ y ∈ X, Known S (lift y)) :
    ∃ d : ℕ, 0 < d ∧ ∀ y, Reach X y → Reach S (d • y) := by
  classical
  have gen : ∃ d : ℕ, 0 < d ∧ ∀ y ∈ X, Reach S (d • y) := by
    induction X, h using Set.Finite.induction_on with
    | empty => exact ⟨1,by decide,by simp⟩
    | @insert z T _ _ ih =>
      obtain ⟨d,hd,r⟩ := ih (fun y hy => g y (Set.mem_insert_of_mem _ hy))
      obtain ⟨a,ha,q⟩ := (span_iff p).mp (g z (Set.mem_insert _ _))
      refine ⟨d*a,Nat.mul_pos hd ha,fun y hy => ?_⟩
      rcases Set.mem_insert_iff.mp hy with rfl|m
      · rw [mul_smul]
        exact q.times d
      rw [Nat.mul_comm,mul_smul]
      exact (r _ m).times a
  obtain ⟨d,hd,r⟩ := gen
  refine ⟨d,hd,?_⟩
  rintro _ ⟨n,w⟩
  induction w with
  | nil => rw [smul_zero]; exact ⟨0,Word.nil⟩
  | step h _ ih => rw [smul_add]; exact (r _ h).plus ih

end AnySource
end KSFinal
