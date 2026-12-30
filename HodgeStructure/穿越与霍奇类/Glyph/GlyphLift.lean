import GlyphRational

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {A : List (I → ℚ)}

theorem liftLoop (h : ∀ i, ∃ a ∈ A, a i ≠ 0) : loopless (liftTable A) := by
  intro i
  obtain ⟨a,ha,hb⟩ := h i
  exact ⟨liftRow a,List.mem_map.mpr ⟨a,ha,rfl⟩,mt (liftEntry a i).mp hb⟩

theorem liftDep (s : Set I) : qDep A s ↔ dependent (liftTable A) s := by
  constructor
  · rintro ⟨t,hn,hs,hz⟩
    obtain ⟨v,D,hd,h⟩ := integerVersion t
    refine ⟨v,⟨?_,?_⟩,?_⟩
    · intro hv
      apply hn
      funext i
      have he := h i
      rw [hv,Pi.zero_apply,Int.cast_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left hd
    · intro i hi
      rw [← Int.cast_eq_zero (α:=ℚ), h,hs i hi,mul_zero]
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      rw [liftEval]
      have he : qdot b (fun i => (v i : ℚ)) = D * qdot b t := by
        simp only [qdot,h,Finset.mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      rw [he,hz b hb,mul_zero]
  · rintro ⟨v,⟨hn,hs⟩,hz⟩
    refine ⟨fun i => (v i : ℚ),?_,?_,?_⟩
    · intro h
      apply hn
      funext i
      exact Int.cast_eq_zero (α := ℚ) |>.mp (congrFun h i)
    · intro i hi
      simp only [hs i hi,Int.cast_zero]
    · intro a ha
      exact (liftEval a v).mp (hz _ (List.mem_map.mpr ⟨a,ha,rfl⟩))

theorem rationalSupports {F : ℤ} (hf : 1 ≤ F) (h : ∀ i, ∃ a ∈ A, a i ≠ 0) :
    ∃ (m : I → ℤ) (C : ℤ), (∀ i, 1 ≤ m i) ∧ 0 < C ∧
      ∀ s : Set I, (qDep A s → Arises m s C) ∧ (Arises m s (F*C) → qDep A s) := by
  obtain ⟨m,C,hp,hc,hg⟩ := allSupports hf (liftLoop h)
  exact ⟨m,C,hp,hc,fun s => by rw [liftDep]; exact hg s⟩

end
end FiniteHodge
