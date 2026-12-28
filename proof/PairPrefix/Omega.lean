module

public import PairPrefix.Quartic

/-! PAIR-CHARTS. Solving the lower three-slot representative at every actual height, including a zero residue. -/
@[expose] public section
namespace MultiplicationBudget.PairPrefix
open Filter Topology Set ABCCommon Polynomial
noncomputable section

variable {p : Base} {P G D F H₀ L₀ f g h v : ℝ[X]} {A W Y : Space ℝ}
  {m n k : ℕ} {b c d e : ℝ}

lemma low_form (hf : f ∈ E) : ∃ r s t u : ℝ, f = shiftRows r s t + C u := by
  obtain ⟨q,hq,r,rfl⟩ := splitRow hf
  obtain ⟨z,hz,s,rfl⟩ := splitRow hq
  obtain ⟨u,t,rfl⟩ := Submodule.mem_span_pair.mp hz
  refine ⟨r,s,t,u,?_⟩
  simp only [smul_eq_C_mul,shiftRows]
  ring

lemma low_fourth (hf : f ∈ E) (d e : ℝ) :
    (f*quart d e).natDegree ≤ 8 ∧ (f*quart d e).coeff 7 = 0 := by
  obtain ⟨r,s,t,u,rfl⟩ := low_form hf
  rw [add_mul,shift_expansion]
  unfold quart
  refine ⟨?_,?_⟩
  · compute_degree!
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
  norm_num

lemma omega_rows (p : Base) :
    (Ω p).coeff 6 = p 5 ∧ (Ω p).coeff 5 = p 6 ∧
    (Ω p).coeff 3 = p 1*p 5+p 0*p 6+p 7 := by
  have he : Ω p =
      C (p 5)*X^6 + C (p 6)*X^5 + C (p 0*p 5)*X^4 +
        C (p 1*p 5+p 0*p 6+p 7)*X^3 + C (p 1*p 6)*X^2 := by
    simp only [Ω,L,quart,map_add,map_mul]
    ring
  rw [he]
  simp only [coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

lemma omega_solve (hf : Head 8 F) (d e : ℝ) (hv : v.natDegree ≤ 8) (hz : v.coeff 7 = 0) :
    ∃ w x y : ℝ, v+Ω (data F d e w x y) ∈ addRow E F := by
  let a := v.coeff 8
  let w := a*F.coeff 6-v.coeff 6
  let x := a*F.coeff 5-v.coeff 5
  let y := a*F.coeff 3-v.coeff 3-e*w-d*x
  let p := data F d e w x y
  have h : v+Ω p-C a*F ∈ E := by
    have hu := omega_cap p
    obtain ⟨h₆,h₅,h₃⟩ := omega_rows p
    apply low_rows ((natDegree_sub_le ..).trans
      (max_le ((natDegree_add_le ..).trans (max_le hv (hu.trans (by decide))))
        ((natDegree_C_mul_le ..).trans hf.degree.le)))
    · rw [coeff_sub,coeff_add,coeff_C_mul,coeff_eq_zero_of_natDegree_lt
        (hu.trans_lt (by decide : 6 < 8)),hf.top]
      unfold a;ring
    · rw [coeff_sub,coeff_add,coeff_C_mul,hz,coeff_eq_zero_of_natDegree_lt
        (hu.trans_lt (by decide : 6 < 7)),show F.coeff 7 = 0 from hf.center]
      ring
    · rw [coeff_sub,coeff_add,coeff_C_mul,h₆]
      change v.coeff 6 + w - a*F.coeff 6 = 0
      unfold w;ring
    · rw [coeff_sub,coeff_add,coeff_C_mul,h₅]
      change v.coeff 5 + x - a*F.coeff 5 = 0
      unfold x;ring
    rw [coeff_sub,coeff_add,coeff_C_mul,h₃]
    change v.coeff 3 + (e*w+d*x+y) - a*F.coeff 3 = 0
    unfold y;ring
  exact ⟨w,x,y,by simpa [p,addRow] using (addRow E F).add_mem (oldRow h) (cMul a (newRow E F))⟩

end
end MultiplicationBudget.PairPrefix
