import PackedSupport
/-! BELLMAN support test: a pivot absent from the actual generator-degree list
must be below a genuine repeated generator degree in that same list. -/
namespace MF25.ChapterSix.PackedShapes
open Polynomial Submodule StructureCompetition.PencilSelection MF25.ChapterSix.PackedBudget MF25.ChapterSix.PackedSupport
open scoped Polynomial
noncomputable section
variable {V : Reg} {D : Finset ℕ} {e : ℕ → ℝ[X]} {s : Finset ℝ}
variable {p q : ℝ[X]} {a b z : ℕ}
def possible (G : List ℕ) (z : ℕ) : Prop :=
  z∈G ∨ ∃ i j : Fin G.length, i≠j ∧ G.get i=G.get j ∧ z<G.get i
instance (G : List ℕ) (z : ℕ) : Decidable (possible G z) := by unfold possible;infer_instance

theorem pivot_collision {L : List ℝ[X]} (hp : p ∈ hull ⊥ L) (hn : p≠0) :
    possible (L.map natDegree) p.natDegree := by
  classical
  let x := L.get
  have hspan : hull ⊥ L ≤ span ℝ (Set.range x) :=
    hull_le bot_le (fun f hf => subset_span (List.mem_iff_get.mp hf))
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan hp)
  have atRow (d : ℕ) : ∑ i, c i * (x i).coeff d = p.coeff d := by
    rw [←hc,←lcoeff_apply,map_sum]
    simp only [lcoeff_apply,smul_eq_C_mul,coeff_C_mul]
  let A := Finset.univ.filter (fun i => c i≠0 ∧ x i≠0)
  have nz : ∃ i : Fin L.length, c i * (x i).coeff p.natDegree ≠ 0 := by
    by_contra! hh
    have hh' := Finset.sum_eq_zero (fun i (_ : i∈(Finset.univ : Finset (Fin L.length))) => hh i)
    rw [atRow,coeff_natDegree] at hh';exact (leadingCoeff_ne_zero.mpr hn) hh'
  obtain ⟨i₀,hi₀⟩ := nz
  have hc₀ : c i₀≠0 := left_ne_zero_of_mul hi₀
  have hx₀ : (x i₀).coeff p.natDegree≠0 := right_ne_zero_of_mul hi₀
  have hnot₀ : x i₀≠0 := by intro hh;rw [hh,coeff_zero] at hx₀;exact hx₀ rfl
  have h₀ : i₀∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc₀,hnot₀⟩
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image A (fun i => (x i).natDegree) ⟨i₀,h₀⟩
  have hm' := (Finset.mem_filter.mp hm).2
  have hbig := (le_natDegree_of_ne_zero hx₀).trans (hmax _ h₀)
  rcases hbig.eq_or_lt with eq|lt
  · exact Or.inl (List.mem_map.mpr ⟨x m,L.get_mem m,eq.symm⟩)
  have oth : ∃ i : Fin L.length, i≠m ∧ (x i).natDegree=(x m).natDegree := by
    by_contra! no
    have hsum : ∑ i, c i*(x i).coeff (x m).natDegree = c m*(x m).coeff (x m).natDegree := by
      apply Finset.sum_eq_single_of_mem m (Finset.mem_univ _)
      intro i _ him
      by_cases hci : c i=0
      · simp [hci]
      by_cases hxi : x i=0
      · simp [hxi]
      have hle := hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hci,hxi⟩)
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hle (no _ him)),mul_zero]
    rw [atRow,coeff_eq_zero_of_natDegree_lt lt,coeff_natDegree] at hsum
    exact (mul_ne_zero hm'.1 (leadingCoeff_ne_zero.mpr hm'.2)) hsum.symm
  obtain ⟨k,hkm,hkd⟩ := oth
  let lift (i : Fin L.length) : Fin (L.map natDegree).length := ⟨i.val, by simp⟩
  have lift_get (i : Fin L.length) : (L.map natDegree).get (lift i)=(x i).natDegree := by
    simp [List.get_eq_getElem,lift,x]
  refine Or.inr ⟨lift k,lift m,fun hh => hkm (Fin.ext (congrArg (fun m : Fin (L.map natDegree).length => m.val) hh)),?_,?_⟩
  · simpa only [lift_get] using hkd
  simpa only [lift_get,hkd] using lt

theorem history_pivot {l : GateWord} (hist : GateHistory l V) (H : GateRows V D e)
    (hp : GateInput V p) (hq : GateInput V q) (ha : p.natDegree=a) (hb : q.natDegree=b)
    (ho : b≤a) (hn : p*q∉V) (hz : (rowRemainder D e (p*q)).natDegree=z) :
    possible (degrees D a b) z := by
  obtain ⟨hw,hd,_,haug,_⟩ := H.new_column hn
  have hold := original_support (a:=a) (b:=b) hist H
  have hup := augment_le hold (new_product H hp hq ha hb ho)
  rw [haug] at hup
  have H' := pivot_collision (hup (new_mem V _)) hw.ne_zero
  rwa [degrees_exact H,hd,hz] at H'

#print axioms pivot_collision
#print axioms history_pivot
end
end MF25.ChapterSix.PackedShapes
