import PowerSlotsChern

namespace PowerSlots

open Finset

theorem rank_slots {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (K A : Type) [Field K] [CharZero K] [AddCommGroup A] :
    ∃ (t : ℕ) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (d : ι → ℕ) (e : Fin (2*n) ↪ ι),
      0 < t ∧ (∀ i, t < d i) ∧ (∀ j, d (e j) = t+1) ∧
      (∀ (m : ℕ) (H x : A),
        ((Fintype.card ι+n) * (m*t)^p) • H -
          (((2*n * (m * (t+1))^p) • H - x) +
           (∑ i ∈ univ \ (univ.map e), (m * d i)^p) • H) = x) ∧
      (∀ (i : ι) (j : Fin n) (c : K), Function.Surjective (cut i j c)) ∧
      (∀ (T : Box ι (Fin n) K →ₗ[K] Box ι (Fin n) K) (u v : K),
        Checks T (e ⟨0,by omega⟩) ⟨0,hn⟩ u v →
          (∃ c : K, ∀ z, T z = c • z) ∧ (u ≠ v → T = 0)) := by
  classical
  obtain ⟨t,ι,f,d,e,ht,h1,h2,h3⟩ := degrees hp hn (2*n)
  exact ⟨t,ι,f,inferInstance,d,e,ht,h1,h2,fun m => subtract_slots d e h2 m (h3 m),
    fun i j c => cut_onto i j c, fun _ _ _ h => all_cuts h⟩

end PowerSlots
