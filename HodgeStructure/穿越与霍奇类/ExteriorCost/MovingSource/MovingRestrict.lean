import MovingDual

noncomputable section

namespace MovingSource

open Module Filter Topology

open scoped Matrix Matrix.Norms.Elementwise

variable {I N : Type*} [Fintype I] [Fintype N]

def restrict (J : Finset I) : Blocks I N →ₗ[ℂ] Blocks J N :=
  { toFun x i := x i.val
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def ann (U : Submodule ℂ (Blocks I N)) : Submodule ℂ (Blocks I N) :=
  U.dualAnnihilator.comap pairing

theorem cut_pair (J : Finset I) (x y : Blocks I N)
    (hx : ∀ i, i ∉ J → x i=0) :
    pairing (restrict J x) (restrict J y) = pairing x y := by
  rw [pair_val,pair_val]
  conv_rhs =>
    rw [← Finset.sum_subset (Finset.subset_univ J) (by intro i _ hi; simp [hx i hi])]
  exact (Finset.sum_subtype J (fun i => Iff.rfl) (fun i => ∑ a, ∑ b, x i a b * y i a b)).symm

theorem cut_rank (U : Submodule ℂ (Blocks I N)) (J : Finset I) :
    finrank ℂ (localPart (ann U) J) ≤
      finrank ℂ (U.map (restrict J)).dualAnnihilator := by
  classical
  let R := localPart (ann U) J
  let L := (pairing.comp (restrict J)).domRestrict R
  have hs (x : R) : L x ∈ (U.map (restrict J)).dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨y,hy,rfl⟩
    change pairing (restrict J x.val) (restrict J y)=0
    rw [cut_pair J _ _ x.property.2]
    exact (Submodule.mem_dualAnnihilator _).mp x.property.1 _ hy
  let e := L.codRestrict _ hs
  have inj : Function.Injective e := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro x hx
    have h : pairing (restrict J x.val)=0 := congrArg Subtype.val hx
    have he : restrict J x.val=0 := faithful (by rw [h,map_zero])
    apply Subtype.ext
    funext i
    by_cases hi : i∈J
    · exact congrFun he ⟨i,hi⟩
    · exact x.property.2 _ hi
  exact LinearMap.finrank_le_finrank_of_injective inj

theorem count_blocks :
    finrank ℂ (Blocks I N) = Fintype.card I * (Fintype.card N)^2 := by
  rw [finrank_pi_fintype]
  simp [finrank_matrix,pow_two]

theorem sum_count (U : Submodule ℂ (Blocks I N)) (J : Finset I) :
    finrank ℂ (U.map (restrict J)) + finrank ℂ (localPart (ann U) J)
      ≤ J.card * (Fintype.card N)^2 := by
  have h := Nat.add_le_add_left (cut_rank U J) (finrank ℂ (U.map (restrict J)))
  rw [Subspace.finrank_add_finrank_dualAnnihilator_eq,count_blocks,Fintype.card_coe] at h
  exact h

theorem budget (U : Submodule ℂ (Blocks I N))
    (h : ∀ J : Finset I, J.card*(Fintype.card N-1)^2 ≤ finrank ℂ (U.map (restrict J))) :
    ∀ J, finrank ℂ (localPart (ann U) J) ≤ J.card*(2*Fintype.card N-1) := by
  intro J
  have hb := Nat.add_le_add_right (h J) (finrank ℂ (localPart (ann U) J))
  have hh := hb.trans (sum_count U J)
  have ar (n : ℕ) : n^2=(n-1)^2+(2*n-1) := by
    cases n with
    | zero => decide
    | succ n =>
      rw [Nat.succ_sub_one,show 2*(n+1)-1=2*n+1 by omega]
      ring
  rw [ar (Fintype.card N), Nat.mul_add] at hh
  exact Nat.le_of_add_le_add_left hh

end MovingSource
