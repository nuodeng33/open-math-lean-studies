import KSFullRatCoefficients

namespace KSGram
open KSFull Finset
open scoped Matrix
noncomputable section

structure Radial (x : ℝ) : Prop where
  nz : x ≠ 0
  square : QCoeff (x^2)

def QLine (X : M ℝ) : Prop := ∃ s : ℝ, Radial s ∧ QMatrix (s • X)

def QAxis (u : V6) := ∀ i, QCoeff (u i)

def QRay (u : V6) := ∃ r : ℝ, Radial r ∧ QAxis (r • u)

variable {x y : ℝ} {X Y : M ℝ} {u : V6}

theorem Radial.one : Radial 1 := ⟨one_ne_zero,by simpa using QCoeff.one⟩

theorem Radial.mul (p : Radial x) (q : Radial y) : Radial (x*y) :=
  ⟨mul_ne_zero p.nz q.nz,by rw [mul_pow]; exact p.square.mul q.square⟩

theorem QMatrix.line (p : QMatrix X) : QLine X :=
  ⟨1,Radial.one,by rw [one_smul]; exact p⟩

theorem QLine.mul (p : QLine X) (q : QLine Y) : QLine (X*Y) := by
  obtain ⟨a,h,e⟩ := p
  obtain ⟨b,k,f⟩ := q
  exact ⟨a*b,h.mul k,by simpa only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm b a] using e.mul f⟩

theorem QLine.neg (p : QLine X) : QLine (-X) := by
  obtain ⟨a,h,e⟩ := p
  exact ⟨a,h,by rw [smul_neg]; exact e.neg⟩

theorem QLine.conj (p : QLine X) (q : QMatrix Y) : QMatrix (conjugate X Y) := by
  obtain ⟨a,h,e⟩ := p
  have k := ((e.mul q).mul e.trans).scale h.square.inv
  rw [Matrix.transpose_smul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul a a,←pow_two,
      inv_smul_smul₀ (pow_ne_zero 2 h.nz)] at k
  exact k

theorem QLine.real (p : QLine X) (q : QLine Y) : QLine (realX X Y) := by
  obtain ⟨a,h,e⟩ := p
  obtain ⟨b,k,f⟩ := q
  have r := ((e.mul f).mul e).scale h.square.inv
  have s : QMatrix (b • (X*Y*X)) := by
    rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,smul_mul_assoc,
        smul_smul a a,←pow_two,inv_smul_smul₀ (pow_ne_zero 2 h.nz)] at r
    exact r
  refine ⟨b,k,?_⟩
  rw [realX,smul_comm,smul_sub]
  exact (f.sub s).scale ⟨1/2,by norm_num⟩

theorem QLine.imag (p : QLine X) (q : QLine Y) : QLine (imagX X Y) := by
  obtain ⟨a,h,e⟩ := p
  obtain ⟨b,k,f⟩ := q
  have r := (e.mul f).add (f.mul e)
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul] at r
  rw [mul_comm b] at r
  refine ⟨a*b,h.mul k,?_⟩
  rw [imagX,smul_comm,smul_add]
  exact r.scale ⟨1/2,by norm_num⟩

theorem QAxis.matrix (p : QAxis u) : QMatrix (negVec u) :=
  QMatrix.total _ (fun i => (qS i).scale (p i))

theorem QAxis.ray (p : QAxis u) : QRay u :=
  ⟨1,Radial.one,by rw [one_smul]; exact p⟩

theorem QRay.scaled {s : ℝ} (_p : Radial s) (h : QAxis (s • u)) : QMatrix (s • negVec u) := by
  simpa only [negVec,Pi.smul_apply,smul_eq_mul,smul_sum,smul_smul] using h.matrix

theorem QRay.line (p : QRay u) : QLine (negVec u) := by
  obtain ⟨s,h,k⟩ := p
  exact ⟨s,h,scaled h k⟩

theorem QRay.conjugateSum (p : QRay u) (i : Fin 6) : QMatrix (u i • negVec u) := by
  obtain ⟨s,h,k⟩ := p
  have e := ((scaled h k).scale (k i)).scale h.square.inv
  simp only [Pi.smul_apply,smul_eq_mul,smul_smul] at e
  rw [mul_right_comm s (u i) s,←pow_two,inv_mul_cancel_left₀ (pow_ne_zero _ h.nz)] at e
  exact e

end
end KSGram
