import OddTest

namespace OddSource

open MulAction

variable {G I A : Type*} [Group G] [Finite G] [Finite I] [MulAction G I]
  [IsPretransitive G I] [CommGroup A] {p a : ℕ} [hp : Fact p.Prime]
  {w : List I}

theorem testTrivial [Finite (Test G A p w)]
    (hd : Nat.card I = p ^ a) (hw : ¬ p ∣ w.length)
    (f : Test G A p w) : f = 1 := by
  by_contra hf
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  let : MulAction G (Test G A p w) := move
  have hcard : p ∣ Nat.card (Test G A p w) := by
    have h := orderOf_dvd_natCard f
    rw [testOrder f hf] at h
    exact h
  have hz : (1 : Test G A p w) ∈ fixedPoints P.toSubgroup (Test G A p w) := by
    apply mem_fixedPoints.mpr
    intro s
    apply Subtype.ext
    rfl
  obtain ⟨z, hfix, hne⟩ :=
    P.isPGroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point _ hcard hz
  let : IsPretransitive P.toSubgroup I := transitive_sylow P hd
  have hconst (i j : I) : z.val j = z.val i := by
    obtain ⟨g, hg⟩ := exists_smul_eq P.toSubgroup j i
    have hs := congrArg (fun u : Test G A p w => u.val i) (mem_fixedPoints.mp hfix g)
    change z.val ((g : G)⁻¹ • i) = z.val i at hs
    rw [Subgroup.smul_def] at hg
    have hh : (g : G)⁻¹ • i = j := by rw [← hg, inv_smul_smul]
    rwa [hh] at hs
  have hl : z ^ w.length = 1 := by
    apply Subtype.ext
    funext i
    have hm : (fun j => z.val ((1 : G) • j)) = Function.const I (z.val i) :=
      funext (fun j => hconst i _)
    have he := z.property.2 1
    rw [hm, List.map_const, List.prod_replicate] at he
    exact he
  exact hw (testOrder z hne.symm ▸ orderOf_dvd_iff_pow_eq_one.mpr hl)

theorem primeDetection [Finite A] (hd : Nat.card I = p ^ a)
    (hw : ¬ p ∣ w.length) (z : I → A) (hz : ∀ i, z i ^ p = 1)
    (hread : ∀ g : G, (w.map fun i => z (g • i)).prod = 1) : z = 1 :=
  congrArg Subtype.val (testTrivial hd hw (⟨z, hz, hread⟩ : Test G A p w))

end OddSource
