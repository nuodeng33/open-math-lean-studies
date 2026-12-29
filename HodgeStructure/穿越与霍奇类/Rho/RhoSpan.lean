import RhoPoly

open MvPolynomial Submodule
noncomputable section
namespace DoublePlane

abbrev x : Poly := X 0
abbrev y : Poly := X 1
abbrev z : Poly := X 2
def form := sextic x y z

def generators : Set Poly :=
  {p | (∃ i j : ℕ, i+j ≤ 8 ∧ p = x^2*y^2*word x y z 8 i j) ∨
       (∃ l : Fin 3, (l = 0 ∨ l = 1) ∧ ∃ i j : ℕ, i+j ≤ 7 ∧
        p = red l form (word x y z 7 i j))}

def W : Submodule ℚ Poly := span ℚ generators

theorem basic (l : Fin 3) (hl : l = 0 ∨ l = 1) (i j : ℕ) (h : i+j ≤ 7) :
    W.mkQ (red l form (word x y z 7 i j)) = 0 :=
  Submodule.Quotient.mk_eq_zero _ |>.mpr
    (subset_span (show _ ∈ generators from Or.inr ⟨l,hl,i,j,h,rfl⟩))

theorem interior (i j : ℕ) (ha : 2 ≤ i) (hb : 2 ≤ j) (h : i+j ≤ 12) :
    W.mkQ (lane x y z i j) = 0 := by
  rw [mkQ_apply,Submodule.Quotient.mk_eq_zero]
  apply subset_span
  refine Or.inl ⟨i-2,j-2,by omega,?_⟩
  unfold lane word
  rw [show 12-i-j = 8-(i-2)-(j-2) by omega]
  have hi : x^i = x^2*x^(i-2) := by rw [← pow_add,Nat.add_sub_of_le ha]
  have hj : y^j = y^2*y^(j-2) := by rw [← pow_add,Nat.add_sub_of_le hb]
  rw [hi,hj]
  ring

theorem quotient_rows (l : Fin 3) (u v : Poly)
    (hu : pderiv l u = 1) (hv : pderiv l v = 0) (hz : pderiv l z = 0)
    (h : ∀ i j : ℕ, i+j ≤ 7 → W.mkQ (red l (sextic u v z) (word u v z 7 i j)) = 0) :
    Relation (fun i j => W.mkQ (lane u v z i j)) := by
  intro i j he
  have hf := h i j he
  rw [formula l u v z hu hv hz i j he] at hf
  simpa only [map_sub,map_add,map_smul] using hf

theorem swap_word (d i j : ℕ) : word y x z d i j = word x y z d j i := by
  rw [word,word,mul_comm (y^i),show d-i-j=d-j-i by omega]

theorem vanish : Vanish (fun i j => W.mkQ (lane x y z i j)) := by
  refine ⟨interior,?_,?_⟩
  · exact quotient_rows 0 x y (pderiv_X_self 0) (pderiv_X_of_ne (by decide : (1:Fin 3) ≠ 0))
      (pderiv_X_of_ne (by decide : (2:Fin 3) ≠ 0)) (basic 0 (Or.inl rfl))
  · have ht : reflect (fun i j => W.mkQ (lane x y z i j)) =
        fun i j => W.mkQ (lane y x z i j) := by
      funext i j
      exact congrArg W.mkQ (swap_word 12 i j).symm
    rw [ht]
    refine quotient_rows 1 y x (pderiv_X_self 1) (pderiv_X_of_ne (by decide : (0:Fin 3) ≠ 1))
      (pderiv_X_of_ne (by decide : (2:Fin 3) ≠ 1)) ?_
    intro i j h
    have he : sextic y x z = form := by unfold form sextic; ring
    rw [he,swap_word]
    exact basic 1 (Or.inr rfl) j i (by omega)

/-- Every degree twelve monomial is a rational linear combination of the
two derivative families and the x² y² multiples of octics. -/
theorem degree_twelve (i j k : ℕ) (h : i+j+k = 12) :
    x^i*y^j*z^k ∈ span ℚ generators := by
  have hm : W.mkQ (lane x y z i j) = 0 := exhausted vanish i j (by omega)
  unfold lane word at hm
  rw [show 12-i-j=k by omega,mkQ_apply,Submodule.Quotient.mk_eq_zero] at hm
  exact hm

end DoublePlane
end