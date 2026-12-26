module

public import MatrixCertificates.MultiplicationClassifyTree

@[expose] public section

namespace MultiplicationBudget.Classify32
open Polynomial MultiplicationBudget.Normal Symbolic SparseGate
noncomputable section

abbrev sixProfile := [0,1,2,4,6]
abbrev SpecialArgs (α : Type) := α ⊕ (Unit ⊕ gaps 8 sixProfile)

def specialGate {α : Type} (bs : Basis α) : Basis (SpecialArgs α) :=
  let old := liftBasis (Sum.inl : α→SpecialArgs α) bs
  let H := Normal.factor old 4 []
  let G := Normal.factor old 3 []
  let a : Coeff (SpecialArgs α) := MvPolynomial.X (Sum.inr (Sum.inl ()))
  let correction := ∑ k : gaps 8 sixProfile,
      (MvPolynomial.X (Sum.inr (Sum.inr k)) : Coeff (SpecialArgs α)) • (X: (Coeff (SpecialArgs α))[X])^(k:ℕ)
  (H^2+a • (H*G)+correction)::old

private theorem real_special (B : List ℝ[X]) (c : Compatible B sixProfile)
    (xs ys : List ℝ) :
    ∃ a : ℝ, ∃ old ∈ spanList B, ∃ w : gaps 8 sixProfile→ℝ,
      Normal.factor B 4 xs * Normal.factor B 4 ys =
      old + ((Normal.factor B 4 [])^2+a • (Normal.factor B 4 []*Normal.factor B 3 [])+
        ∑ k : gaps 8 sixProfile, w k • (X : ℝ[X])^(k:ℕ)) := by
  have len : B.length=4 := by have := c.length_eq; simp [sixProfile] at this; omega
  rcases B with _|⟨h,B⟩ <;> simp only [List.length_nil,List.length_cons] at len
  · omega
  rcases B with _|⟨g,B⟩ <;> simp only [List.length_nil,List.length_cons] at len
  · omega
  rcases B with _|⟨b,B⟩ <;> simp only [List.length_nil,List.length_cons] at len
  · omega
  rcases B with _|⟨x,B⟩ <;> simp only [List.length_nil,List.length_cons] at len
  · omega
  obtain rfl : B=[] := List.length_eq_zero_iff.mp (by omega)
  have dg (f : ℝ[X]) (i : ℕ) (hi : i≤4) (hf : Normal.factor [h,g,b,x] i []=f) :
      f.natDegree=sixProfile[i]?.getD 0 := by
    rw [←hf];exact (c.factor_spec (by simpa using hi) []).2
  have dh : h.natDegree=6 := dg h 4 (by decide) (by simp [Normal.factor,linearPart])
  have gg : g.natDegree=4 := dg g 3 (by decide) (by simp [Normal.factor,linearPart])
  have bb : b.natDegree=2 := dg b 2 (by decide) (by simp [Normal.factor,linearPart])
  have xx : x.natDegree=1 := dg x 1 (by decide) (by simp [Normal.factor,linearPart])
  let L (v : List ℝ) := linearPart [b,x] v.tail
  have lo (v : List ℝ) : (L v).natDegree≤2 := by
    dsimp [L]
    cases v.tail with
    | nil => simp [linearPart]
    | cons u l =>
      cases l with
      | nil => simpa [linearPart,bb] using (natDegree_smul_le u b).trans bb.le
      | cons t l =>
        simp only [linearPart,add_zero]
        apply (natDegree_add_le ..).trans
        exact max_le ((natDegree_smul_le u b).trans bb.le)
          ((natDegree_smul_le t x).trans (by omega))
  have fac (v : List ℝ) : Normal.factor [h,g,b,x] 4 v =
      h + v.head?.getD 0 • g + L v := by
    cases v <;> simp [Normal.factor,linearPart,L,add_assoc]
  let a := xs.head?.getD 0
  let b' := ys.head?.getD 0
  let z := (h*(L xs+L ys)) + ((a • g+L xs)*(b' • g+L ys))
  have zdeg : z.natDegree≤8 := by
    apply (natDegree_add_le ..).trans
    apply max_le
    · exact (natDegree_mul_le ..).trans (by
        have e := (natDegree_add_le (L xs) (L ys)).trans (max_le (lo xs) (lo ys))
        omega)
    · apply (natDegree_mul_le ..).trans
      have small (t:ℝ) (v : List ℝ) : (t • g+L v).natDegree ≤ 4 :=
        (natDegree_add_le ..).trans (max_le ((natDegree_smul_le t g).trans gg.le) ((lo v).trans (by decide)))
      have m := small a xs
      have n := small b' ys
      omega
  obtain ⟨old,ho,w,eq⟩ := correction_parameters c _ _ zdeg
  refine ⟨a+b',old,ho,w,?_⟩
  rw [fac xs,fac ys]
  simp only [Normal.factor,linearPart,List.length_cons,List.length_nil,List.drop_zero,
    List.drop_succ_cons,add_zero, Nat.reduceSub, Nat.reduceAdd]
  change (h+a • g+L xs)*(h+b' • g+L ys) =
    old+(h^2+(a+b') • (h*g)+∑ k : gaps 8 sixProfile,w k • (X:ℝ[X])^(k:ℕ))
  change h*(L xs+L ys) + (a • g+L xs)*(b' • g+L ys) =
    old+∑ k : gaps 8 sixProfile,w k • (X:ℝ[X])^(k:ℕ) at eq
  simp only [smul_eq_C_mul,map_add] at eq ⊢
  linear_combination eq

theorem special_step {α : Type} {bs : Basis α} {n : ℕ}
    (next : Accounts (specialGate bs) (sixProfile++[12]) n) :
    Branch bs sixProfile n 4 4 := by
  obtain ⟨q,hq,ok⟩ := next
  refine ⟨q,hq,?_⟩
  intro u xs ys V p hx hy c inc prog hd
  obtain ⟨a,old,ho,v,eq⟩ := real_special (spec u bs) c xs ys
  let w : SpecialArgs α→ℝ := Sum.elim u (Sum.elim (fun _=>a) v)
  let f := Normal.factor (spec u bs) 4 xs * Normal.factor (spec u bs) 4 ys
  have model : spec w (specialGate bs) = (f-old)::spec u bs := by
    unfold specialGate
    change _ :: spec w (liftBasis _ bs) = _
    rw [spec_lift]
    congr 1
    change Polynomial.map _ (_+_) = _
    simp only [smul_eq_C_mul,Polynomial.map_add, Polynomial.map_pow,Polynomial.map_mul,
      Polynomial.map_C,map_factor,List.map_nil,Polynomial.map_sum,Polynomial.map_X,MvPolynomial.eval_X]
    change Normal.factor (spec w (liftBasis _ bs)) 4 [] ^ 2 + C a *
      (Normal.factor (spec w (liftBasis _ bs)) 4 [] *
        Normal.factor (spec w (liftBasis _ bs)) 3 []) +
      ∑ k : gaps 8 sixProfile,C (v k)*X^(k:ℕ) = f-old
    rw [spec_lift]
    change Normal.factor (spec u bs) 4 [] ^ 2 + C a *
      (Normal.factor (spec u bs) 4 [] * Normal.factor (spec u bs) 3 []) +
      ∑ k : gaps 8 sixProfile,C (v k)*X^(k:ℕ) = f-old
    unfold f
    simp only [smul_eq_C_mul] at eq
    linear_combination -eq
  have hi : 4 ≤ (spec u bs).length := by have := c.length_eq; simp [sixProfile] at this; omega
  have df : f.natDegree=12 := c.product_degree hi hi xs ys
  apply ok w V p _ _ prog hd
  · rw [model,←df]
    exact subtract_old_compatible c ((c.factor_spec hi xs).1.mul (c.factor_spec hi ys).1) ho
      (by rw [df];decide)
  · rw [model]
    exact inc.trans (preserve_old ho)

end
end MultiplicationBudget.Classify32
