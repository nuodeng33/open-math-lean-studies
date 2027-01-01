import ReesScale

namespace KSRees

variable {ι R : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
variable {v : ι → ℕ} {b a p : ℕ} {A B F : Matrix ι ι R}

theorem formula (w : R) (hm : ∀ i, v i ≤ b)
    (hf : admits v 0 F) (hact : A^a = w^p • F) :
    (change w v b A)^a = w^(a*b + p) • change w v 0 F := by
  rw [(change_pow w (enough A hm) a).2,hact]
  simpa only [Nat.add_zero] using change_scalar w hf p (a*b)

theorem vanish (w : R) {r m : ℕ} (h : w^m=0) (hr : m ≤ r) : w^r=0 := by
  rw [← Nat.add_sub_of_le hr,pow_add,h,zero_mul]

theorem above (w : R) (hm : ∀ i, v i ≤ b) (hf : admits v 0 F)
    (h : A^a = w^(a-1) • F) {m : ℕ} (hw : w^m=0) (ha : m < a*(b+1)) :
    (change w v b A)^a = 0 := by
  rw [formula w hm hf h]
  rw [Nat.mul_add, Nat.mul_one] at ha
  rw [vanish w hw (r := a*b+(a-1)) (by omega),zero_smul]

theorem critical (w : R) (hm : ∀ i, v i ≤ b) (hf : admits v 0 F)
    (h : A^a = w^a • F) {m : ℕ} (hw : w^m=0) (ha : m ≤ a*(b+1)) :
    (change w v b A)^a = 0 := by
  rw [formula w hm hf h, ← Nat.mul_succ, vanish w hw ha,zero_smul]

def grade (v : ι → ℕ) (F : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun i j => if v i = v j then F i j else 0

omit [Fintype ι] [DecidableEq ι] in
theorem top_congr (w : R) (hf : admits v 0 F) (hw : w^(b+1)=0) :
    w^b • change w v 0 F = w^b • grade v F := by
  ext i j
  simp only [change,grade, Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  rcases lt_trichotomy (v i) (v j) with e|e|e
  · rw [ite_eq_right (by omega),mul_zero,← mul_assoc,← pow_add,
        vanish w hw (by omega),zero_mul]
  · simp [e]
  · simp [hf i j (by omega)]

theorem square_error (w : R) (hm : ∀ i, v i ≤ b) (hf : admits v 0 F)
    (h : A^2 = w • F) (hw : w^(2*(b+1))=0) :
    (change w v b A)^2 = w^(2*b+1) • grade v F := by
  have h1 : A^2 = w^1 • F := by rw [pow_one,h]
  rw [formula w hm hf h1]
  apply top_congr w hf
  rwa [show 2*b+1+1=2*(b+1) by omega]

omit [DecidableEq ι] in
theorem observe_one (w : R) (hm : ∀ i, v i ≤ b) (hf : admits v 0 B)
    (e : R) (h : (A*B).trace = w*e) :
    (change w v b A * change w v 0 B).trace = w^(b+1)*e := by
  rw [observed w (enough A hm) hf,Nat.add_zero,h,← mul_assoc,← pow_succ]

end KSRees