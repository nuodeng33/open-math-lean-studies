module

public import StructureCompetition.PrefixFamilies.PlanePath

/-! PREFIX-CONTACT §7. Any prescribed affine plane gives dense degree 24, for ordinary targets of either sign. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

variable {Θ : Set Parameters} {v w o : Parameters} {P Q W Y : ℝ[X]} {a : ℝ}

theorem lift_track (inc : ∀ x y, planePoint o v w x y ∈ Θ) (ha : a ≠ 0)
    (h : W.Monic) (d : W.natDegree = 12)
    (p : P.natDegree ≤ 6) (q : Q.natDegree ≤ 6) (hz : P.coeff 0 = 0)
    (nz : minor v w P Q ≠ 0) : vector 24 (C a * track W P Q) ∈ image Θ 2 24 := by
  obtain ⟨mon,dim⟩ := track_degree h d p q
  obtain ⟨θ,mem,U,pr,out⟩ := track_run h d inc p q hz nz
  exact ⟨_,(natDegree_C_mul ha).trans dim,mul_ne_zero (C_ne_zero.mpr ha) mon.ne_zero,
    ⟨θ,mem,U,pr,mul_C_mem a out⟩,rfl⟩

theorem continuous_track (W P Q U V : ℝ[X]) (a : ℝ) :
    Continuous fun t : ℝ => vector 24 (C a * track W (along P U t) (along Q V t)) := by
  apply continuous_pi
  intro i
  simp only [vector,track,coeff_sub,coeff_add,pow_two,coeff_mul,along_row]
  fun_prop

theorem dense_track (inc : ∀ x y, planePoint o v w x y ∈ Θ) (ind : independent v w)
    (ha : a ≠ 0) (h : W.Monic) (d : W.natDegree = 12)
    (p : P.natDegree ≤ 6) (q : Q.natDegree ≤ 6) (hz : P.coeff 0 = 0) :
    vector 24 (C a * track W P Q) ∈ closure (image Θ 2 24) := by
  obtain ⟨U,V,_,du,uz,dv,nz⟩ := witness_plane ind
  have ne : eval 1 (lineTest v w P Q U V) ≠ 0 := by
    rw [line_eval]
    simpa [along] using nz
  have eq := path_closure _ (continuous_track W P Q U V a) _ ne
    (S:=image Θ 2 24) (fun t ht => lift_track inc ha h d (along_low p du.le t)
      (along_low q dv t) (by rw [along_row,hz,uz];ring)
      (by rwa [line_eval] at ht))
  simpa only [along,sub_zero,map_one,one_mul,map_zero,zero_mul,add_zero] using eq

theorem decompose_twenty_four (mon : Y.Monic) (deg : Y.natDegree = 24) :
    ∃ W P Q : ℝ[X], W.Monic ∧ W.natDegree = 12 ∧ P.natDegree ≤ 6 ∧
      Q.natDegree ≤ 6 ∧ P.coeff 0 = 0 ∧ Y = track W P Q := by
  obtain ⟨W,root⟩ := root_exists (s:=12) (by decide) mon deg
  have lo : (W^2-Y).natDegree < W.natDegree := root.error.trans_eq root.degree.symm
  obtain ⟨P,Q,_,pd,hz,qd,eq⟩ := prepare_plane
    (root.monic.add_of_left (degree_lt_degree lo))
    ((natDegree_add_eq_left_of_natDegree_lt lo).trans root.degree)
  refine ⟨W,P,Q,root.monic,root.degree,pd.le,qd,hz,?_⟩
  rw [track,←eq]
  ring

theorem plane_dense (h : includesPlane Θ) : hasDense Θ 2 24 := by
  obtain ⟨o,v,w,ind,inc⟩ := h
  intro x hx
  obtain ⟨d,nz⟩ := polynomial_degree hx
  obtain ⟨mon,deg⟩ := monicAt_row (p := polynomial x) d (by decide)
  obtain ⟨W,P,Q,hw,dw,hp,hq,hz,eq⟩ := decompose_twenty_four mon deg
  have h := dense_track inc ind (leadingCoeff_ne_zero.mpr nz) hw dw hp hq hz
  have scale : C (polynomial x).leadingCoeff * track W P Q = polynomial x := by
    rw [←eq,monicAt,show (polynomial x).coeff 24 = (polynomial x).leadingCoeff by
      unfold leadingCoeff; rw [d],←mul_assoc,←map_mul,
      mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr nz),map_one,one_mul]
  rwa [scale,show vector 24 (polynomial x) = x from funext (polynomial_coeff x)] at h

theorem plane_dense_max (h : includesPlane Θ) : IsGreatest {r | hasDense Θ 2 r} 24 :=
  ⟨plane_dense h,fun _ hd => hasDense.bound hd⟩

end
end StructureCompetition.PrefixFamilies
