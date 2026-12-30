import CrownJoin
import CrownDelete
import CrestCost

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {h r : ℕ} {M : Ideal ℤ[X]} {a : ℤ[X]} {ι : Type} [Fintype ι]

def commonTest (h r : ℕ) (a : ℤ[X]) :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q : ℕ, 0 < q → h = q * p^r → a ∈ stair p q

theorem certify_at (hh : 0 < h) (hr : below h r) (hn : 0 < r)
    (hM : M.IsMaximal) (ha : commonTest h r a) (z : ι → ℤ[X]) :
    away h M * a ∈ multipliers (relations z (law h)) (r+1) := by
  have hc : (meets h M).card ≤ r+1 :=
    collide_max hh hr (fun _ hi => (meets_iff.mp hi).1) hM (fun _ hi => (meets_iff.mp hi).2)
  by_cases hle : (meets h M).card ≤ r
  · exact fewer hh hle z
  have hfull : (meets h M).card = r+1 := by omega
  obtain ⟨p,q,j,hp,ho,hq,he,hj,h1,h2⟩ := attain hh hr hn hM hfull
  obtain ⟨b,hb,c,hc',e⟩ := Submodule.mem_sup.mp (join_stair hp hq hj (ha p hp ho q hq he))
  rw [←e,mul_add]
  exact (multipliers _ _).add_mem (delete_one hh hfull z h1 hb) (delete_one hh hfull z h2 hc')

theorem certify (hh : 0 < h) (hr : below h r) (hn : 0 < r)
    (ha : commonTest h r a) (z : ι → ℤ[X]) :
    a ∈ multipliers (relations z (law h)) (r+1) := by
  intro t ht
  apply glue
  intro P hP
  refine ⟨away h P,away_nonzero h hP,?_⟩
  rw [←mul_smul]
  exact certify_at hh hr hn hP ha z t ht

theorem exact_multiplier (hh : 0 < h) (hr : below h r) (hn : 0 < r) (c : ℤ[X]) :
    (∀ (ι : Type) [Fintype ι] (z : ι → ℤ[X]), c ∈ multipliers (relations z (law h)) (r+1)) ↔
    commonTest h r c := by
  constructor
  · exact fun hl p hp ho q hq he => unavoidable hp (hp.odd_of_ne_two ho) hn hq he c hl
  · exact fun ht _ _ z => certify hh hr hn ht z

end
end LocalArity
