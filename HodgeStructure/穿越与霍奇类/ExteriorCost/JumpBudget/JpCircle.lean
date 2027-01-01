import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

noncomputable section

open Finset Classical
namespace Jump

abbrev G := AddCircle (1 : ℚ)

def K (p : ℕ) : Finset G := (range p).image fun (i : ℕ) => ((i:ℚ)/p : ℚ)

theorem cardK {p : ℕ} (hp : 0 < p) : (K p).card = p := by
  let z : G := ((1 : ℚ)/p : ℚ)
  have hz : addOrderOf z = p := by
    simpa [z] using AddCircle.addOrderOf_div_of_gcd_eq_one (p:=(1:ℚ)) (m:=1) hp
      (Nat.gcd_one_left p)
  have eq (i : ℕ) : (((i:ℚ)/p:ℚ) : G) = i • z := by
    unfold z
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  unfold K
  rw [card_image_of_injOn,card_range]
  intro i hi j hj h
  simp only [mem_coe,mem_range] at hi hj
  change (((i:ℚ)/p:ℚ) : G) = (((j:ℚ)/p:ℚ) : G) at h
  rw [eq i,eq j] at h
  exact nsmul_injOn_Iio_addOrderOf (x:=z) (by simpa [hz] using hi)
    (by simpa [hz] using hj) h

theorem memK {p : ℕ} (hp : 0 < p) {x : G} :
    x ∈ K p ↔ p • x = 0 := by
  simp [K, AddCircle.nsmul_eq_zero_iff hp]

theorem zeroK {p : ℕ} (hp : 0 < p) : 0 ∈ K p := (memK hp).mpr (smul_zero _)

theorem subK {p : ℕ} (hp : 0 < p) {x y : G} (hx : x ∈ K p) (hy : y ∈ K p) :
    x-y ∈ K p := by
  rw [memK hp, smul_sub, (memK hp).mp hx, (memK hp).mp hy,sub_zero]

theorem injectK {p M : ℕ} (pp : p.Prime) (cop : ¬p ∣ M)
    {u : G} (hu : u ∈ K p) (zero : M • u = 0) : u = 0 := by
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((memK pp.pos).mp hu)
  have h := addOrderOf_dvd_iff_nsmul_eq_zero.mpr zero
  rcases (Nat.dvd_prime pp).mp hd with h1|h1
  · have hf := addOrderOf_nsmul_eq_zero u
    rwa [h1, one_smul] at hf
  · exact False.elim (cop (h1 ▸ h))

theorem permK {p M : ℕ} (pp : p.Prime) (cop : ¬p ∣ M) :
    (K p).image (fun u => M • u) = K p := by
  apply eq_of_subset_of_card_le
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    rw [memK pp.pos,smul_comm, (memK pp.pos).mp hv, smul_zero]
  rw [card_image_of_injOn]
  intro a ha b hb h
  change M • a = M • b at h
  exact sub_eq_zero.mp (injectK pp cop (subK pp.pos ha hb)
    (by rw [smul_sub,h,sub_self]))

end Jump
