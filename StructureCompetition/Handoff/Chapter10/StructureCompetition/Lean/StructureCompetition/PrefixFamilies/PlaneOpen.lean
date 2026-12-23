module

public import StructureCompetition.PrefixFamilies.Domain

/-! PREFIX-CONTACT §7. The same real plane gives an open set of genuine, unnormalized outputs. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

variable {Θ : Set Parameters} {v w : Parameters}

theorem short_witness (h : independent v w) :
    ∃ P Q : ℝ[X], P.Monic ∧ P.natDegree = 6 ∧ P.coeff 0 = 0 ∧
      Q.natDegree < 6 ∧ minor v w P Q ≠ 0 := by
  obtain ⟨P,Q,m,d,z,c,n⟩ := witness_plane h
  refine ⟨P,Q-C (Q.coeff 6)*P,m,d,z,?_,?_⟩
  · apply lose_row (by decide) ((natDegree_sub_le ..).trans (max_le c
      ((natDegree_C_mul_le ..).trans d.le)))
    have top : P.coeff 6 = 1 := by rw [←d,m.coeff_natDegree]
    rw [coeff_sub,coeff_C_mul,top,mul_one,sub_self]
  have eq : minor v w P (Q-C (Q.coeff 6)*P) = minor v w P Q := by
    simp only [minor,dot,coeff_sub,coeff_C_mul]
    ring
  rwa [eq]

theorem short_residual {P Q : ℝ[X]} (hu : RootAtInfinity 6 Q P) :
    (Q-(P-C (P.coeff 0))^2).natDegree ≤ 6 := by
  let c := P.coeff 0
  have eq : Q-(P-C c)^2 = -(P^2-Q) + C (2*c)*P - C (c^2) := by
    rw [map_mul,map_ofNat,map_pow]
    ring
  rw [eq]
  apply (natDegree_sub_le ..).trans
  refine max_le ((natDegree_add_le ..).trans (max_le ?_ ?_)) (by simp)
  · rw [natDegree_neg]
    exact hu.error.le
  exact (natDegree_C_mul_le ..).trans hu.degree.le

theorem plane_open (h : includesPlane Θ) : hasOpen Θ 2 24 := by
  obtain ⟨o,v,w,ind,inc⟩ := h
  obtain ⟨W,cw,hw⟩ := continuous_root (s:=12) (by decide) (normalized_continuous 24)
    (fun x => (normalized_spec x (by decide)).1)
    (fun x => (normalized_spec x (by decide)).2)
  let H := fun x : domain 24 => W x + ((W x)^2 - normalizedTarget x)
  have ch : RowContinuous H := cw.add (cw.square.sub (normalized_continuous _))
  have upper (x : domain 24) : (H x).Monic ∧ (H x).natDegree = 12 := by
    have lo := (hw x).error.trans_eq (hw x).degree.symm
    exact ⟨(hw x).monic.add_of_left (degree_lt_degree lo),
      (natDegree_add_eq_left_of_natDegree_lt lo).trans (hw x).degree⟩
  obtain ⟨U,cu,hu⟩ := continuous_root (s:=6) (by decide) ch (fun x => (upper x).1)
    (fun x => (upper x).2)
  let N := fun x => U x - C ((U x).coeff 0)
  let B := fun x => H x - (N x)^2
  have cn : RowContinuous N := cu.sub (RowContinuous.constant (cu 0))
  have cb : RowContinuous B := ch.sub cn.square
  let S := {x : domain 24 | minor v w (N x) (B x) ≠ 0}
  have op : IsOpen S := isOpen_ne_fun (((cn.dot_row v).mul (cb.dot_row w)).sub
    ((cn.dot_row w).mul (cb.dot_row v))) continuous_const
  refine on_domain S op ?_ ?_
  · obtain ⟨P,Q,m,d,z,c,n⟩ := short_witness ind
    let R := P^2 + Q
    have dp : (P^2).natDegree = 12 := by rw [natDegree_pow,d]
    have less : Q.natDegree < (P^2).natDegree := by omega
    have mr : R.Monic := (m.pow 2).add_of_left (degree_lt_degree less)
    have dr : R.natDegree = 12 := (natDegree_add_eq_left_of_natDegree_lt less).trans dp
    obtain ⟨x,eq⟩ := ordinary_point (P:=R^2) (r:=24) (by rw [natDegree_pow,dr]) (mr.pow 2)
    have ew : W x = R := (hw x).unique ⟨mr,dr,by rw [eq,sub_self];simp⟩
    have eh : H x = R := by simp [H,ew,eq]
    have eu : U x = P := (hu x).unique ⟨m,d,by rw [eh];simpa [R] using c⟩
    have en : N x = P := by simp [N,eu,z]
    have eb : B x = Q := by simp [B,eh,en,R]
    exact ⟨x,show minor v w (N x) (B x) ≠ 0 by rwa [en,eb]⟩
  intro x hx
  have nd : (N x).natDegree ≤ 6 :=
    (natDegree_sub_le ..).trans (max_le (hu x).degree.le (by simp))
  have nz : (N x).coeff 0 = 0 := by simp [N]
  have out := lift_track inc (lead_ne x) (hw x).monic (hw x).degree nd
    (show (B x).natDegree ≤ 6 from short_residual (hu x)) nz hx
  have eq : track (W x) (N x) (B x) = normalizedTarget x := by unfold track B H;ring
  rwa [eq,recover_target] at out

theorem plane_maxima (h : includesPlane Θ) :
    IsGreatest {r | hasOpen Θ 2 r} 24 ∧ IsGreatest {r | hasDense Θ 2 r} 24 :=
  ⟨⟨plane_open h,fun _ ho => hasOpen.bound ho⟩,plane_dense_max h⟩

end
end StructureCompetition.PrefixFamilies
