import WeakFiberData

namespace StructureCompetition.PencilSelection.WeakFiber
open Polynomial Module Filter Topology
open scoped ContDiff Polynomial
noncomputable section

theorem short_read (v : Seven) (i : Fin 7) : (short v).coeff i.val = v i := by
  rw [short,← lcoeff_apply,map_sum,Finset.sum_eq_single i]
  · rw [lcoeff_apply,coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro j _ hj
    rw [lcoeff_apply,coeff_C_mul_X_pow,ite_eq_right (fun h => hj (Fin.ext h.symm))]
  simp

theorem short_injective : Function.Injective short := by
  intro v w e
  funext i
  rw [← short_read v i,← short_read w i,e]

private theorem pivot {p a b : ℝ[X]} {n : ℕ} {s t : ℝ}
    (hp : p.Monic) (hd : p.natDegree = n)
    (ha : a.natDegree < n) (hb : b.natDegree < n)
    (h : C s*p+a = C t*p+b) : s=t ∧ a=b := by
  have e := congrArg (fun q : ℝ[X] => q.coeff n) h
  have hm : p.coeff n = 1 := hd ▸ hp.coeff_natDegree
  simp only [coeff_add,coeff_C_mul,hm,mul_one,
    coeff_eq_zero_of_natDegree_lt ha,coeff_eq_zero_of_natDegree_lt hb] at e
  have hst := add_right_cancel e
  rw [hst] at h
  exact ⟨hst,add_left_cancel h⟩

private theorem tail_eq (P : Prefix) (R S R' S' : Seven)
    (he : short R * P.H + short S = short R' * P.H + short S') :
    R=R' ∧ S=S' := by
  have e : (short R-short R')*P.H = short S'-short S := by
    rw [sub_mul,sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm (short S')] using he
  have hr : R=R' := by
    by_contra h
    have hz : short R-short R' ≠ 0 := sub_ne_zero.mpr (short_injective.ne h)
    have de := congrArg natDegree e
    have dh := (natDegree_sub_le (short S') (short S)).trans (max_le (short_bound S') (short_bound S))
    rw [natDegree_mul hz (monic_H P).ne_zero,degree_H] at de
    omega
  rw [hr] at he
  exact ⟨hr,short_injective (add_left_cancel he)⟩

private theorem after_sq (P : Prefix) (t : ℝ) (R S : Seven) :
    (C t*(P.H*P.H)+(short R*P.H+short S)).natDegree < 20 := by
  refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · exact (natDegree_C_mul_le _ _).trans_lt (natDegree_mul_le.trans_lt (by rw [degree_H]; decide))
  exact (natDegree_add_le _ _).trans_lt (max_lt
    (natDegree_mul_le.trans_lt ((Nat.add_le_add (short_bound _) (degree_H _).le).trans_lt (by decide)))
    ((short_bound _).trans_lt (by decide)))

private theorem below_sq (P : Prefix) (R S : Seven) :
    (short R*P.H+short S).natDegree < 16 :=
  (natDegree_add_le _ _).trans_lt (max_lt
    (natDegree_mul_le.trans_lt ((Nat.add_le_add (short_bound _) (degree_H _).le).trans_lt (by decide)))
    ((short_bound _).trans_lt (by decide)))

private theorem head_eq {x y : Input} (he : head x = head y) : x.1=y.1 := by
  unfold head at he
  obtain ⟨a,b,c,d,e,f,g,h⟩ := Prefix.mk.inj he
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
  · exact g
  · exact h

private theorem high_eq {x y : Input} (he : head x = head y) (hf : high x = high y) :
    x.2.1 = y.2.1 := by
  let P := head y
  have t : Top 20 (P.T * P.H) := (top_T P).product (top_H P) (by decide) (by decide)
  have s : Top 16 (P.H * P.H) := (top_H P).product (top_H P) (by decide) (by decide)
  simp only [high,he,add_assoc] at hf
  have h := add_left_cancel hf
  obtain ⟨ha,hb⟩ := pivot t.1 t.2.1 (after_sq _ _ _ _) (after_sq _ _ _ _) h
  obtain ⟨hc,hd⟩ := pivot s.1 s.2.1 (below_sq _ _ _) (below_sq _ _ _) hb
  obtain ⟨hr,hs⟩ := tail_eq _ _ _ _ _ hd
  exact Prod.ext ha (Prod.ext hc (Prod.ext hr hs))

private theorem low_eq {x y : Input} (he : head x = head y) (hf : low x = low y) :
    x.2.2.1 = y.2.2.1 := by
  let P := head y
  have s : Top 16 (P.H * P.H) := (top_H P).product (top_H P) (by decide) (by decide)
  simp only [low,he,add_mul,add_assoc,mul_assoc] at hf
  obtain ⟨hc,hd⟩ := pivot s.1 s.2.1 (below_sq _ _ _) (below_sq _ _ _) (add_left_cancel hf)
  obtain ⟨hr,hs⟩ := tail_eq _ _ _ _ _ hd
  exact Prod.ext hc (Prod.ext hr hs)

private theorem residue_eq {x y : Input} (he : head x = head y) (hf : residue x = residue y) :
    x.2.2.2 = y.2.2.2 := by
  let P := head y
  simp only [residue,he,add_assoc] at hf
  have hh (a b c d e : ℝ) :
      (C a*P.H + (C b*X^4 + (C c*X^2 + (C d*X + C e)))).natDegree < 12 := by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    refine max_lt ((natDegree_C_mul_le _ _).trans_lt (by rw [degree_H]; decide)) ?_
    compute_degree!
  obtain ⟨h0,h⟩ := pivot (monic_T P) (degree_T P) (hh _ _ _ _ _) (hh _ _ _ _ _) hf
  have hl (b c d e : ℝ) :
      (C b*X^4 + (C c*X^2 + (C d*X + C e))).natDegree < 8 := by compute_degree!
  obtain ⟨h1,h⟩ := pivot (monic_H P) (degree_H P) (hl _ _ _ _) (hl _ _ _ _) h
  have heq (n : ℕ) := congrArg (fun p : ℝ[X] => p.coeff n) h
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · simpa [coeff_X_pow,coeff_X] using heq 4
  · simpa [coeff_X_pow,coeff_X] using heq 2
  · simpa [coeff_X_pow,coeff_X] using heq 1
  · simpa [coeff_X_pow,coeff_X] using heq 0

private theorem cancel_scale {r : ℝ} (hr : r ≠ 0) (n : ℕ) :
    Function.Injective (dilate r n) := by
  intro p q h
  ext i
  have e := congrArg (fun a : ℝ[X] => a.coeff i) h
  simp only [dilate_coeff_raw] at e
  exact mul_right_cancel₀ (pow_ne_zero i (inv_ne_zero hr)) (mul_left_cancel₀ (pow_ne_zero n hr) e)

private theorem cancel_prefix {r : ℝ} (hr : r ≠ 0) :
    Function.Injective (scaledPrefix r) := by
  rintro ⟨d,e,u,v,w,a,b,c⟩ ⟨d',e',u',v',w',a',b',c'⟩ h
  simp only [scaledPrefix,Prefix.mk.injEq] at h
  simp only [Prefix.mk.injEq]
  exact ⟨mul_left_cancel₀ (pow_ne_zero 2 hr) h.1,mul_left_cancel₀ (pow_ne_zero 3 hr) h.2.1,
    mul_left_cancel₀ (pow_ne_zero 2 hr) h.2.2.1,mul_left_cancel₀ (pow_ne_zero 3 hr) h.2.2.2.1,
    mul_left_cancel₀ (pow_ne_zero 4 hr) h.2.2.2.2.1,mul_left_cancel₀ (pow_ne_zero 5 hr) h.2.2.2.2.2.1,
    mul_left_cancel₀ (pow_ne_zero 6 hr) h.2.2.2.2.2.2.1,
    mul_left_cancel₀ (pow_ne_zero 7 hr) h.2.2.2.2.2.2.2⟩

def dataAt (r : ℝ) (x : Input) := (prefixAt r x,firstAt r x,secondAt r x,oldAt r x)

theorem data_injective {r : ℝ} (hr : r ≠ 0) : Function.Injective (dataAt r) := by
  intro x y h
  simp only [dataAt,Prod.mk.injEq] at h
  have hp : head x = head y := cancel_prefix hr h.1
  exact Prod.ext (head_eq hp) (Prod.ext (high_eq hp (cancel_scale hr 24 h.2.1))
    (Prod.ext (low_eq hp (cancel_scale hr 20 h.2.2.1)) (residue_eq hp (cancel_scale hr 44 h.2.2.2))))

end
end StructureCompetition.PencilSelection.WeakFiber
