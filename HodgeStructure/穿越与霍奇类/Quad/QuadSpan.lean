import QuadPoly
import QuadZero

open MvPolynomial Submodule
noncomputable section
namespace FourEnds

abbrev x : Poly := X 0
abbrev y : Poly := X 1
abbrev z : Poly := X 2
def polar := x*y*(x^2-4*y^2)
def form := sextic 1 (-16) x y z

theorem form_eq : form = (x+y)*z^5 + polar*(x^2+4*y^2) := by
  unfold form polar sextic
  norm_num
  simp only [map_ofNat]
  ring

def generators : Set Poly :=
  {p | (∃ i j : ℕ, i+j ≤ 8 ∧ p = polar^4*word x y z 8 i j) ∨
       (∃ l : Fin 3, (l = 0 ∨ l = 1) ∧ ∃ i j : ℕ, i+j ≤ 19 ∧
        p = red l form (word x y z 19 i j))}

def W : Submodule ℚ Poly := span ℚ generators

theorem basic (l : Fin 3) (hl : l = 0 ∨ l = 1) (i j : ℕ) (h : i+j ≤ 19) :
    W.mkQ (red l form (word x y z 19 i j)) = 0 :=
  Submodule.Quotient.mk_eq_zero _ |>.mpr
    (subset_span (show _ ∈ generators from Or.inr ⟨l,hl,i,j,h,rfl⟩))

theorem fourth (i j : ℕ) (h : i+j ≤ 8) :
    polar^4*word x y z 8 i j =
    lane x y z (i+12) (j+4) - (16:ℚ) • lane x y z (i+10) (j+6) +
    (96:ℚ) • lane x y z (i+8) (j+8) - (256:ℚ) • lane x y z (i+6) (j+10) +
    (256:ℚ) • lane x y z (i+4) (j+12) := by
  unfold polar lane word
  rw [show 24-(i+12)-(j+4)=8-i-j by omega,show 24-(i+10)-(j+6)=8-i-j by omega,
    show 24-(i+8)-(j+8)=8-i-j by omega,show 24-(i+6)-(j+10)=8-i-j by omega,
    show 24-(i+4)-(j+12)=8-i-j by omega]
  norm_num [Algebra.smul_def,pow_add]
  simp only [map_ofNat]
  ring

theorem quotient_rows (l : Fin 3) (b c : ℚ) (u v : Poly)
    (hu : pderiv l u = 1) (hv : pderiv l v = 0) (hz : pderiv l z = 0)
    (h : ∀ i j : ℕ, i+j ≤ 19 → W.mkQ (red l (sextic b c u v z) (word u v z 19 i j)) = 0) :
    derivative b c (fun i j => W.mkQ (lane u v z i j)) := by
  intro i j he
  have hf := h i j he
  rw [formula l b c u v z hu hv hz i j he] at hf
  simpa only [map_sub,map_add,map_smul] using hf

theorem swap_word (d i j : ℕ) : word y x z d i j = word x y z d j i := by
  rw [word,word,mul_comm (y^i),show d-i-j=d-j-i by omega]

theorem vanish : Rows (fun i j => W.mkQ (lane x y z i j)) := by
  refine ⟨?_,?_,?_⟩
  · exact quotient_rows 0 1 (-16) x y (pderiv_X_self 0) (pderiv_X_of_ne (by decide : (1:Fin 3) ≠ 0))
      (pderiv_X_of_ne (by decide : (2:Fin 3) ≠ 0)) (basic 0 (Or.inl rfl))
  · have ht : (fun i j => W.mkQ (lane x y z j i)) =
        fun i j => W.mkQ (lane y x z i j) := by
      funext i j
      exact congrArg W.mkQ (swap_word 24 i j).symm
    rw [ht]
    refine quotient_rows 1 (-16) 1 y x (pderiv_X_self 1) (pderiv_X_of_ne (by decide : (0:Fin 3) ≠ 1))
      (pderiv_X_of_ne (by decide : (2:Fin 3) ≠ 1)) ?_
    intro i j h
    have he : sextic (-16) 1 y x z = form := by unfold form sextic; ring
    rw [he,swap_word]
    exact basic 1 (Or.inr rfl) j i (by omega)
  · intro i j he
    have hv : W.mkQ (polar^4 * word x y z 8 i j) = 0 :=
      Submodule.Quotient.mk_eq_zero _ |>.mpr
        (subset_span (show _ ∈ generators from Or.inl ⟨i,j,he,rfl⟩))
    rw [fourth i j he] at hv
    simpa only [map_sub,map_add,map_smul] using hv

theorem degree_twenty_four (i j k : ℕ) (h : i+j+k = 24) :
    x^i*y^j*z^k ∈ span ℚ generators := by
  have hm : W.mkQ (lane x y z i j) = 0 := all_zero vanish i j (by omega)
  unfold lane word at hm
  rw [show 24-i-j=k by omega,mkQ_apply,Submodule.Quotient.mk_eq_zero] at hm
  exact hm

end FourEnds
end