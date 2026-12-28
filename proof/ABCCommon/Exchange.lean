module

public import ABCCommon.Tower

/-! Two readouts above an old cutoff force independent last rows, even when the two raw products cancel. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

lemma exchange (hp : p ∈ addRow V q) (out : p ∉ V) : addRow V p = addRow V q := by
  apply le_antisymm (extendRow hp le_sup_left)
  apply extendRow _ le_sup_left
  obtain ⟨u,hu,c,eq⟩ := splitRow hp
  have hc : c ≠ 0 := by intro hz; rw [eq,hz,zero_smul,add_zero] at out; exact out hu
  have he : p-u = c • q := by rw [eq,add_sub_cancel_left]
  have h : p-u ∈ addRow V p := (addRow V p).sub_mem (newRow _ _) (oldRow hu)
  rw [he] at h
  simpa [hc,addRow] using (addRow V p).smul_mem c⁻¹ h

lemma high_assign (hv : Cap V k) (hM : M ∈ addRow (addRow V f) g)
    (hD : D ∈ addRow (addRow V f) g) (hk : k < D.natDegree)
    (hl : D.natDegree < M.natDegree) :
    (f.natDegree = D.natDegree ∧ D ∈ addRow V f ∧ g.natDegree = M.natDegree) ∨
    (f.natDegree = M.natDegree ∧ ∃ c : ℝ, M-c • D ∈ addRow V f) := by
  by_cases low : D ∈ addRow V f
  · have eq := full_deg hv low hk
    have cap : Cap (addRow V f) D.natDegree :=
      (hv.add eq.le).mono (by omega)
    exact .inl ⟨eq,low,full_deg cap hM hl⟩
  have ex := exchange hD low
  rw [←ex] at hM
  obtain ⟨p,hp,c,h⟩ := splitRow hM
  have eq : M-c • D = p := by rw [h,add_sub_cancel_right]
  have hd : (M-c • D).natDegree = M.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt ((natDegree_smul_le ..).trans_lt hl)
  rw [← eq] at hp
  exact .inr ⟨(full_deg hv hp (by omega)).trans hd,c,hp⟩

lemma pair_cap (hv : Cap V k) (hM : M ∈ addRow (addRow V f) g)
    (hD : D ∈ addRow (addRow V f) g) (hk : k < D.natDegree)
    (hl : D.natDegree < M.natDegree) :
    Cap (addRow (addRow V f) g) M.natDegree := by
  rcases high_assign hv hM hD hk hl with ⟨h,_,e⟩|⟨h,_⟩
  · exact ((hv.add h.le).add e.le).mono (by omega)
  have out : D ∉ addRow V f := fun hit => hl.ne ((full_deg hv hit hk).symm.trans h)
  rw [←exchange hD out]
  exact ((hv.add h.le).add hl.le).mono (by omega)

lemma twelve_first (hv : Cap V 8) (hM : M ∈ addRow (addRow V f) g)
    (hD : D ∈ addRow (addRow V f) g) (ed : D.natDegree = 12)
    (em : M.natDegree = 20) (cap : f.natDegree ≤ 16) :
    f.natDegree = 12 ∧ D ∈ addRow V f ∧ g.natDegree = 20 := by
  rcases high_assign hv hM hD (by omega) (by omega) with ⟨h,t,e⟩|⟨h,_⟩
  · exact ⟨h.trans ed,t,e.trans em⟩
  omega

end
end MultiplicationBudget.ABCCommon
