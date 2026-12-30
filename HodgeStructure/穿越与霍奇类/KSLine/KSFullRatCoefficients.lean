import KSFullGramEnd

namespace KSGram
open KSFull Finset
open scoped Matrix
noncomputable section

def QCoeff (x : ℝ) : Prop := ∃ q : ℚ, x=(q:ℝ)
def QMatrix (X : M ℝ) : Prop := ∃ Y : QMat, X=base ℝ Y

variable {x y : ℝ} {X Y : M ℝ}

theorem QCoeff.one : QCoeff 1 := ⟨1,by norm_num⟩
theorem QCoeff.zero : QCoeff 0 := ⟨0,by norm_num⟩
theorem QCoeff.add (p : QCoeff x) (q : QCoeff y) : QCoeff (x+y) := by
  obtain ⟨a,rfl⟩ := p
  obtain ⟨b,rfl⟩ := q
  exact ⟨a+b,(Rat.cast_add _ _).symm⟩
theorem QCoeff.sub (p : QCoeff x) (q : QCoeff y) : QCoeff (x-y) := by
  obtain ⟨a,rfl⟩ := p
  obtain ⟨b,rfl⟩ := q
  exact ⟨a-b,(Rat.cast_sub _ _).symm⟩
theorem QCoeff.mul (p : QCoeff x) (q : QCoeff y) : QCoeff (x*y) := by
  obtain ⟨a,rfl⟩ := p
  obtain ⟨b,rfl⟩ := q
  exact ⟨a*b,(Rat.cast_mul _ _).symm⟩
theorem QCoeff.pow (p : QCoeff x) (n : ℕ) : QCoeff (x^n) := by
  obtain ⟨a,rfl⟩ := p
  exact ⟨a^n,(Rat.cast_pow _ _).symm⟩
theorem QCoeff.inv (p : QCoeff x) : QCoeff x⁻¹ := by
  obtain ⟨a,rfl⟩ := p
  exact ⟨a⁻¹,(Rat.cast_inv _).symm⟩
theorem QCoeff.neg (p : QCoeff x) : QCoeff (-x) := by
  obtain ⟨a,rfl⟩ := p
  exact ⟨-a,(Rat.cast_neg _).symm⟩

theorem QMatrix.entry (p : QMatrix X) (i j : C) : QCoeff (X i j) := by
  obtain ⟨a,rfl⟩ := p
  exact ⟨a i j,rfl⟩

theorem QMatrix.add (p : QMatrix X) (q : QMatrix Y) : QMatrix (X+Y) := by
  obtain ⟨a,rfl⟩ := p
  obtain ⟨b,rfl⟩ := q
  exact ⟨a+b,(map_add _ _ _).symm⟩

theorem QMatrix.sub (p : QMatrix X) (q : QMatrix Y) : QMatrix (X-Y) := by
  obtain ⟨a,rfl⟩ := p
  obtain ⟨b,rfl⟩ := q
  exact ⟨a-b,(map_sub _ _ _).symm⟩

theorem QMatrix.neg (p : QMatrix X) : QMatrix (-X) := by
  obtain ⟨a,rfl⟩ := p
  exact ⟨-a,(map_neg _ _).symm⟩

theorem QMatrix.mul (p : QMatrix X) (q : QMatrix Y) : QMatrix (X*Y) := by
  obtain ⟨a,rfl⟩ := p
  obtain ⟨b,rfl⟩ := q
  exact ⟨a*b,(map_mul _ _ _).symm⟩

theorem QMatrix.trans (p : QMatrix X) : QMatrix Xᵀ := by
  obtain ⟨a,rfl⟩ := p
  exact ⟨aᵀ,rfl⟩

theorem QMatrix.scale (p : QMatrix X) (q : QCoeff x) : QMatrix (x • X) := by
  obtain ⟨a,rfl⟩ := p
  obtain ⟨b,rfl⟩ := q
  exact ⟨b • a,(change_smul ℝ b a).symm⟩

theorem QMatrix.total {I : Type*} [Fintype I] (F : I → M ℝ) (p : ∀ i, QMatrix (F i)) :
    QMatrix (∑ i, F i) := by
  unfold QMatrix at p
  choose Y h using p
  exact ⟨∑ i, Y i,by simp only [h,map_sum]⟩

theorem qAtom (i j : C) : QMatrix (atom i j) := by
  refine ⟨Matrix.single i j 1 - Matrix.single j i 1,?_⟩
  ext a b
  simp [change_apply,atom,Matrix.single_apply]
  split_ifs <;> norm_num

theorem qA : QMatrix A := ⟨actual.P 0,fibreP ℝ 0⟩
theorem qB : QMatrix B := ⟨actual.P 1,fibreP ℝ 1⟩
theorem qD : QMatrix D := ⟨actual.χ,rfl⟩
theorem qS (i : Fin 6) : QMatrix (S i) := ⟨actual.P (rest i),fibreP ℝ _⟩

end
end KSGram
