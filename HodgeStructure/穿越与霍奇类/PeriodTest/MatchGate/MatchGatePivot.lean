import MatchGateSharp

namespace MatchGate
universe u
variable {ι : Type*} {K R : Type u} [Field K] [CommRing R] [Algebra K R]

theorem perturb {I : Ideal R} (h : I ≤ Ring.jacobson R) {x y : R}
    (hy : IsUnit y) (he : x-y ∈ I) : IsUnit x := by
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp hy
  have hm : x*z-1 ∈ I := by
    convert I.mul_mem_right z he using 1
    rw [sub_mul,hz]
  exact (IsUnit.mul_iff.mp (unit_cut h hm)).1

theorem pivot {I J : Ideal R} (h : I ≤ Ring.jacobson R) (hj : J ≤ I)
    {ψ α β : R} (he : IsUnit (α-β)) (hψ : ψ-1 ∈ J) :
    ∃ z ∈ J, ψ*(1-α*z) = 1-β*z := by
  have hu : IsUnit (α*ψ-β) := by
    refine perturb h he ?_
    convert I.mul_mem_left α (hj hψ) using 1
    ring
  obtain ⟨q,hq⟩ := isUnit_iff_exists_inv.mp hu
  refine ⟨q*(ψ-1),J.mul_mem_left q hψ,?_⟩
  linear_combination -(ψ-1)*hq

theorem gate_unit [Fintype ι] {I J : Ideal R} (h : I ≤ Ring.jacobson R) (hj : J ≤ I)
    {ψ : R} (hψ : ψ-1 ∈ J) {l : ι → K} (hl : Gate Finset.univ l) :
    ∃ z ∈ J, ∃ e : ι → Rˣ,
        (∀ i, (1-algebraMap K R (l i)*z)*(e i : R)=1) ∧
        ∃ s : R, IsUnit s ∧ ψ*(∏ i,(e i : R))=s^2 := by
  obtain ⟨i,_,j,_,hne,hg⟩ := hl
  have hu : IsUnit (algebraMap K R (l i) - algebraMap K R (l j)) := by
    rw [← map_sub]
    exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map _
  obtain ⟨z,hz,he⟩ := pivot h hj hu hψ
  have hd (a : K) : IsUnit (1-algebraMap K R a*z) := by
    apply unit_cut h
    convert I.neg_mem (I.mul_mem_left (algebraMap K R a) (hj hz)) using 1
    ring
  let f : K → Rˣ := fun a => (hd a).unit⁻¹
  have hf (a : K) : (1-algebraMap K R a*z)*(f a : R) = 1 := Units.mul_inv (hd a).unit
  have hev : ψ*(f (l j) : R) = (f (l i) : R) := by
    apply (hd (l i)).mul_right_cancel
    rw [mul_right_comm ψ,he,hf, mul_comm (f (l i) : R),hf]
  obtain ⟨y,hy⟩ := hg Rˣ f
  refine ⟨z,hz,fun a => f (l a),fun a => hf (l a),
    (f (l i) : R)*(y : R),(f (l i)).isUnit.mul y.isUnit,?_⟩
  have hprod := congrArg (Units.coeHom R) hy
  simp only [map_prod,map_mul,map_pow,Units.coeHom_apply] at hprod
  rw [hprod]
  linear_combination (f (l i) : R)*(y : R)^2*hev

end MatchGate
