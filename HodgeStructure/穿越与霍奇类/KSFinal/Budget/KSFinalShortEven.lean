import KSFinalSixTests

namespace KSFinal
noncomputable section
namespace Budget
open KSFull KSFinal.Actual KSFinal.Quartic Filter Topology

variable {d : ℚ}

open KSFinal.Forms KSClifford KSClifford.System Background
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)
variable {I : Type} {K : I → IntermediateField ℚ ℝ}

def usable (j : Axis) := ∃ i : Fin 8, i∈short ∧ j=i.succ

theorem small_letter (i : Axis) (hi : i∈four) : usable i := by
  simp only [four,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact ⟨1,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨3,by decide,rfl⟩
  · exact ⟨4,by decide,rfl⟩

theorem commute_even (F : Family ℚ Axis QMat) (z : QMat)
    (hc : ∀ i j, usable i → usable j → F.E i * F.E j * z=z*(F.E i *F.E j))
    (l : List Axis) (hl : l.length%2=0) (ha : ∀ i∈l, usable i) :
    (F.letters l).val*z=z*(F.letters l).val := by
  match l with
  | [] => simp [Family.letters_nil]
  | [_] => simp at hl
  | i::j::q =>
    have hh := hc i j (ha i (by simp)) (ha j (by simp))
    have hq : q.length%2=0 := by rw [List.length_cons,List.length_cons] at hl;omega
    have ht := commute_even F z hc q hq (fun k hk => ha _ (by simp [hk]))
    rw [F.letters_cons,F.letters_cons,← mul_assoc,mul_assoc,ht,← mul_assoc,hh,mul_assoc]

def witness (hd : d≠0) := (system hd).E 6 * (system hd).E 1

theorem witness_unit (hd : d≠0) : IsUnit (witness hd) :=
  ((system hd).isUnit 6).mul ((system hd).isUnit 1)

theorem FamilyData.short_pair (F : FamilyData K d) (h : F.six) (hd : d≠0)
    (z : QMat) (hz : ∀ i, intertwines ℝ d (F.x i) (F.y i) z.transpose) :
    Actual.factor*z=z*Actual.factor ∧ witness hd*z=z*witness hd := by
  have hm (i j : Axis) (hi : usable i) (hj : usable j) :
      (system hd).E i * (system hd).E j * z=z*((system hd).E i * (system hd).E j) := by
    by_cases he : i=j
    · subst j
      rw [(system hd).sq,smul_mul_assoc,mul_smul_comm,mul_one,one_mul]
    obtain ⟨a,ha,rfl⟩ := hi
    obtain ⟨b,hb,rfl⟩ := hj
    have h' := congrArg Matrix.transpose
      (h _ hz b a hb ha (fun w => he (congrArg Fin.succ w.symm)))
    simp only [basic,Matrix.transpose_mul,Matrix.transpose_transpose] at h'
    exact h'.symm
  refine ⟨?_,hm 6 1 ⟨5,by decide,rfl⟩ ⟨0,by decide,rfl⟩⟩
  rw [Actual.factor,← steady hd four (by decide +kernel)]
  apply commute_even _ _ hm
  · rw [Finset.length_toList]
    decide +kernel
  · exact fun i hi => small_letter i (Finset.mem_toList.mp hi)

end Budget
end
end KSFinal
