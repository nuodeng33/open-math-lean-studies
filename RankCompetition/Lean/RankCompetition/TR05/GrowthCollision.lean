module

public import RankCompetition.TR05.RowHigh

/-!
The fixed collision space at the origin. Two-mode coordinates recover
the base velocity using a third mode. Its dimension is exactly 2p−1,
where p is the dimension of one affine tangent space.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Growth
open Block

variable {K Q I : Type} (C : Chart K Q)

def jet : ℝ × (K → ℝ) × (K → ℝ) →ₗ[ℝ] (Q → ℝ) where
  toFun z q := z.1 * C.val 0 q + C.der 0 z.2.1 q +
    if (C.mask q).card = 2 then ∑ i ∈ C.mask q, z.2.2 i else 0
  map_add' a b := by
    ext q
    by_cases h : (C.mask q).card = 2 <;> simp [h,add_mul,sum_add_distrib] <;> ring
  map_smul' a b := by
    ext q
    by_cases h : (C.mask q).card = 2 <;> simp [h,← mul_sum] <;> ring

theorem jet_of_pair {H : Labels I} {y : I → K → ℝ}
    (ha : y H.a = 1) (hb : y H.b = 0) (z : I → K → ℝ) (t : I → ℝ) :
    jet C (t H.b,z H.a,z H.b) = C.head H y z t := by
  ext q
  rw [Chart.head,hb,ha]
  have hh : C.hess 0 1 (z H.b) q =
      if (C.mask q).card = 2 then ∑ i ∈ C.mask q, z H.b i else 0 := by
    by_cases h : 2 ≤ (C.mask q).card
    · exact Radix.mixed_zero h _
    rcases (show (C.mask q).card = 0 ∨ (C.mask q).card = 1 by omega) with hq|hq
    · simp [Chart.hess,Chart.dd,card_eq_zero.mp hq]
    · obtain ⟨i,hi⟩ := card_eq_one.mp hq
      simp [Chart.hess,Chart.dd,Chart.d,hi]
  simp only [jet,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hh]

variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)} (p : Full n)

theorem pair_two (u : ℝ × (Coord p S → ℝ) × (Coord p S → ℝ))
    (hu : jet (chart p S) u = 0)
    (i j : Coord p S) (hne : i.1 ≠ j.1) :
    u.2.2 i + u.2.2 j = 0 := by
  have hij : i ≠ j := fun h => hne (congrArg Sigma.fst h)
  obtain ⟨q,hq⟩ := Radix.cell (p:=p) (S:=S) {i,j} (by
    intro a ha b hb he
    simp only [mem_coe,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | rfl | contradiction | exact (hne he.symm).elim)
  have hh : ((chart p S).mask q).card = 2 := by rw [hq,card_pair hij]
  obtain ⟨ht,hd⟩ := (chart p S).high q hh.ge u.2.1
  have := congrFun hu q
  simpa [jet,ht,hd,hq,hij] using this

theorem jet_injective (hn : ∀ i, 2 ≤ n i) (hd : 3 ≤ S.card) :
    Function.Injective (jet (chart p S)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro u hu
  have get (j : S) : ∃ v : Coord p S, v.1 = j := by
    obtain ⟨k,_,hk⟩ := exists_mem_ne
      (show 1 < (univ : Finset (Fin (n j))).card by simpa using (show 1 < n j from hn j)) (p j)
    exact ⟨⟨j,⟨k,hk⟩⟩,rfl⟩
  have hv : u.2.2 = 0 := by
    funext i
    have hs : 1 < ((univ : Finset S).erase i.1).card := by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_coe]
      omega
    obtain ⟨a,b,ha,hb,hab⟩ := one_lt_card_iff.mp hs
    obtain ⟨j,hj⟩ := get a
    obtain ⟨k,hk⟩ := get b
    have u₁ := pair_two p u hu i j (by rw [hj];exact (mem_erase.mp ha).1.symm)
    have u₂ := pair_two p u hu i k (by rw [hk];exact (mem_erase.mp hb).1.symm)
    have u₃ := pair_two p u hu j k (by rw [hj,hk];exact hab)
    change u.2.2 i = 0
    linarith
  have he : u.1 • (chart p S).val 0 + (chart p S).der 0 u.2.1 = 0 := by
    ext q
    simpa [jet,hv] using congrFun hu q
  obtain ⟨ha,hb⟩ := (chart p S).tangent_kernel _ _ _ he
  exact Prod.ext ha (Prod.ext hb hv)

end Growth
end RankCompetition.TR05.Group
