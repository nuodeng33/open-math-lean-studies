import SixthPacketCubic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination

namespace MF25.ReflectionSixthPacket
open scoped Pointwise
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000
variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem quadratic_space (e w : R) (hp : pForm e w=0) (hq : qForm e w=0) :
    Ideal.span {e,w} * Ideal.span {e,w} ≤ Ideal.span ({w^2}:Set R) := by
  let I := Ideal.span ({w^2}:Set R)
  have hw : w^2 ∈ I := Ideal.subset_span (Set.mem_singleton _)
  unfold pForm at hp
  unfold qForm at hq
  have h1 : (2214400:R)*(e*e)=5760*w^2 := by linear_combination 1120*hp-480*hq
  have h2 : (2214400:R)*(e*w)= -112560*w^2 := by linear_combination 5920*hq-9200*hp
  have hU : IsUnit (2214400:R) := by
    simpa using packet_nat_unit R 2214400 (by decide)
  have he : e*e ∈ I := by
    apply (I.unit_mul_mem_iff_mem hU).mp
    rw [h1]
    exact I.mul_mem_left _ hw
  have hew : e*w ∈ I := by
    apply (I.unit_mul_mem_iff_mem hU).mp
    rw [h2]
    exact I.mul_mem_left _ hw
  rw [Ideal.span_pair_mul_span_pair]
  apply Ideal.span_le.mpr
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact he
  · exact hew
  · rw [mul_comm]
    exact hew
  · rw [←pow_two]
    exact hw

variable (K : Type) [Field K] [Algebra K R]

/-- In any local algebra left by the nine pivots, the two residual
initial forms bound the length by four, without assuming reducedness. -/
theorem packet_length_bound (m : Ideal R) (e w : R)
    (hspan : m=Ideal.span {e,w}) (hjac : m ≤ Ring.jacobson R)
    (hp : pForm e w ∈ m^3) (hq : qForm e w ∈ m^3)
    (res : ∀ x : R, ∃ a : K, x-algebraMap K R a ∈ m) :
    Submodule.span K (Set.range (![1,e,w,w^2] : Fin 4 → R)) = ⊤ ∧
    Module.finrank K R ≤ 4 := by
  let v : Fin 4 → R := ![1,e,w,w^2]
  let M := Submodule.span K (Set.range v)
  have h0 := packet_cube_zero m e w hspan hjac hp hq
  rw [h0,Ideal.mem_bot] at hp hq
  have hq2 : m*m ≤ Ideal.span ({w^2}:Set R) := by rw [hspan];exact quadratic_space e w hp hq
  have he : e ∈ m := by rw [hspan];exact Ideal.subset_span (by simp)
  have hw : w ∈ m := by rw [hspan];exact Ideal.subset_span (by simp)
  have hw2 : w^2 ∈ m^2 := by rw [pow_two,pow_two];exact Ideal.mul_mem_mul hw hw
  have hM (i : Fin 4) (a : K) : algebraMap K R a * v i ∈ M := by
    rw [←Algebra.smul_def]
    exact M.smul_mem a (Submodule.subset_span (Set.mem_range_self i))
  have htop : M = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a,ha⟩ := res x
    rw [hspan] at ha
    obtain ⟨u,v',hs⟩ := Ideal.mem_span_pair.mp ha
    obtain ⟨b,hb⟩ := res u
    obtain ⟨c,hc⟩ := res v'
    have hmem := hq2 ((m*m).add_mem (Ideal.mul_mem_mul hb he) (Ideal.mul_mem_mul hc hw))
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hmem
    obtain ⟨d,hd⟩ := res r
    have hzero : w^2*(r-algebraMap K R d)=0 := by
      have h := Ideal.mul_mem_mul hw2 hd
      rw [←pow_succ,h0,Ideal.mem_bot] at h
      exact h
    have hm := M.add_mem (M.add_mem (M.add_mem (hM 0 a) (hM 1 b)) (hM 2 c)) (hM 3 d)
    have hh : x=algebraMap K R a * v 0+algebraMap K R b * v 1+
        algebraMap K R c * v 2+algebraMap K R d * v 3 := by
      change x=algebraMap K R a * 1 + algebraMap K R b * e +
        algebraMap K R c * w + algebraMap K R d * w^2
      linear_combination -hs + hr + hzero
    exact hh.symm ▸ hm
  exact ⟨htop,by simpa using finrank_le_of_span_eq_top htop⟩

#print axioms quadratic_space
#print axioms packet_length_bound
end MF25.ReflectionSixthPacket
