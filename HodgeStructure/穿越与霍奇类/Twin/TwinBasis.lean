import TwinTransfer

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I]

def parity (z : I → Bool) := (↑(orientationBit z : ℤ) : ℝ)

def Anti (f : (I → Bool) → ℝ) (s : Finset I) :=
  ∀ i ∈ s, ∀ z, f (sheetFlip i z) = - f z

omit [Fintype I] in
theorem commute_flip (i j : I) (z : I → Bool) :
    sheetFlip i (sheetFlip j z) = sheetFlip j (sheetFlip i z) := by
  funext a
  by_cases ha : a = i <;> by_cases hb : a = j <;> simp [sheetFlip,ha,hb] <;> grind

omit [Fintype I] in
theorem flip_twice (i : I) (z : I → Bool) :
    sheetFlip i (sheetFlip i z) = z := (sheetFlip i).symm_apply_apply z

theorem parity_flip (i : I) (z : I → Bool) :
    parity (sheetFlip i z) = - parity z := by
  simp [parity,flip_one]

omit [DecidableEq I] in
theorem parity_sq (z : I → Bool) : parity z * parity z = 1 := by
  rw [parity,← Int.cast_mul,← Units.val_mul,Int.units_mul_self]
  simp

omit [DecidableEq I] in
theorem parity_abs (z : I → Bool) : |parity z| = 1 := by
  rcases Int.units_eq_one_or (orientationBit z) with h|h <;> simp [parity,h]

theorem face_piece (i : I) {f : (I → Bool) → ℝ}
    (h : ∀ z, f (sheetFlip i z) = f z) : faceSum f := by
  refine ⟨fun j z => if j=i then f z else 0, ?_, ?_⟩
  · intro j z
    by_cases he : j=i <;> simp [he,h]
  · intro z; simp

theorem face_add {f g : (I → Bool) → ℝ} (hf : faceSum f) (hg : faceSum g) :
    faceSum (fun z => f z + g z) := by
  obtain ⟨u,hu,fu⟩ := hf
  obtain ⟨v,hv,gv⟩ := hg
  exact ⟨fun i z => u i z + v i z,fun i z => by simp only [hu,hv],
    fun z => by simp only [fu,gv,sum_add_distrib]⟩

theorem split_faces (f : (I → Bool) → ℝ) (s : Finset I) :
    ∃ g, Anti g s ∧ faceSum (fun z => f z - g z) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨f,by simp [Anti],⟨fun _ _ => 0,by simp,by simp⟩⟩
  | @insert i s _ ih =>
    obtain ⟨g,hg,hf⟩ := ih
    let k := fun z => (g z - g (sheetFlip i z))/2
    refine ⟨k,?_,?_⟩
    · intro j hj z
      rcases mem_insert.mp hj with rfl | h
      · dsimp [k]
        rw [flip_twice]
        ring
      · dsimp [k]
        rw [commute_flip i j,hg j h,hg j h]
        ring
    · have he : faceSum (fun z => g z - k z) := by
        apply face_piece i
        intro z
        dsimp [k]
        rw [flip_twice]
        ring
      simpa using face_add hf he

omit [Fintype I] in
theorem change_to {f : (I → Bool) → ℝ} (h : ∀ i z, f (sheetFlip i z) = f z)
    (x y : I → Bool) (s : Finset I) (hs : ∀ i ∉ s, x i = y i) : f x = f y := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    exact congrArg f (funext fun i => hs i (notMem_empty i))
  | @insert i s _ ih =>
    by_cases he : x i = y i
    · apply ih
      intro j hj
      by_cases hji : j=i
      · exact hji ▸ he
      exact hs j (by simp [hji,hj])
    rw [← h i x]
    apply ih
    intro j hj
    by_cases hji : j=i
    · subst j
      simp [sheetFlip]
      cases hx : x i <;> cases hy : y i <;> simp_all
    simp [sheetFlip,hji,hs j (by simp [hji,hj])]

theorem last_coefficient (g : (I → Bool) → ℝ) (h : Anti g univ) :
    ∃ a : ℝ, ∀ z, g z = parity z * a := by
  let u := fun z => parity z * g z
  have hu : ∀ i z, u (sheetFlip i z) = u z := by
    intro i z
    simp [u,h i (mem_univ i),parity_flip]
  refine ⟨u (fun _ => false),fun z => ?_⟩
  rw [change_to hu (fun _ => false) z univ (by simp)]
  dsimp [u]
  rw [← mul_assoc,parity_sq,one_mul]

end
end RulingTrace
