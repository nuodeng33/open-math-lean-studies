import OddOrbits

namespace OddSource

variable {G I A : Type*} [Group G] [MulAction G I] [CommGroup A]

def tests (G A : Type*) [Group G] [MulAction G I] [CommGroup A]
    (p : ℕ) (w : List I) : Subgroup (I → A) where
  carrier := {f | (∀ i, f i ^ p = 1) ∧ (∀ g : G, (w.map fun i => f (g • i)).prod = 1)}
  one_mem' := by
    refine ⟨by simp, fun _ => ?_⟩
    change (w.map (Function.const I (1 : A))).prod = 1
    rw [List.map_const, List.prod_replicate, one_pow]
  mul_mem' := by
    intro f g hf hg
    refine ⟨?_, fun t => ?_⟩
    · intro i
      rw [Pi.mul_apply, mul_pow, hf.1 i, hg.1 i, one_mul]
    · change (w.map fun i => f (t • i) * g (t • i)).prod = 1
      rw [List.prod_map_mul, hf.2 t, hg.2 t, one_mul]
  inv_mem' := by
    intro f hf
    refine ⟨?_, fun t => ?_⟩
    · intro i
      rw [Pi.inv_apply, inv_pow, hf.1 i, inv_one]
    · have he := map_list_prod invMonoidHom (w.map fun i => f (t • i))
      rw [hf.2 t, map_one, List.map_map] at he
      exact he.symm

variable {w : List I} {p : ℕ}

abbrev Test (G A : Type*) [Group G] [MulAction G I] [CommGroup A] (p : ℕ) (w : List I) :=
  ↥(tests G A p w)

@[instance_reducible] def move : MulAction G (Test G A p w) where
  smul t f := ⟨fun i => f.val (t⁻¹ • i), by
    refine ⟨fun i => f.property.1 _, fun s => ?_⟩
    simpa only [mul_smul] using f.property.2 (t⁻¹ * s)⟩
  one_smul f := by
    apply Subtype.ext
    funext i
    change f.val ((1 : G)⁻¹ • i) = f.val i
    simp
  mul_smul a b f := by
    apply Subtype.ext
    funext i
    change f.val ((a * b)⁻¹ • i) = f.val (b⁻¹ • a⁻¹ • i)
    simp only [mul_inv_rev, mul_smul]

theorem testOrder [hp : Fact p.Prime] (f : Test G A p w) (hf : f ≠ 1) :
    orderOf f = p := by
  have hh : f ^ p = 1 := by
    apply Subtype.ext
    funext i
    exact f.property.1 i
  exact ((Nat.dvd_prime hp.out).mp (orderOf_dvd_iff_pow_eq_one.mpr hh)).resolve_left
    (fun h => hf (orderOf_eq_one_iff.mp h))

end OddSource
