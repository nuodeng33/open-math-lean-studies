import KSFinalMtJetTrace

namespace KSFinal
namespace MomentTrace



open Module

variable {K B : Type*} [Field K] [AddCommGroup B] [Module K B] [FiniteDimensional K B]

theorem kernel_comp (u v : Module.End K B) :
    finrank K (LinearMap.ker (u.comp v)) ≤
      finrank K (LinearMap.ker u) + finrank K (LinearMap.ker v) := by
  have h := v.lift_rank_comap_le (LinearMap.ker u)
  simp only [← Submodule.finrank_eq_rank, Cardinal.lift_natCast] at h
  exact_mod_cast h

theorem kernel_powers (u : Module.End K B) (n : ℕ) :
    finrank K (LinearMap.ker (u ^ n)) ≤ n * finrank K (LinearMap.ker u) := by
  induction n with
  | zero =>
    simp
    exact LinearMap.ker_eq_bot.mpr fun _ _ h => h
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (kernel_comp (u ^ n) u).trans (Nat.add_le_add_right ih _)

theorem length_coker (u : Module.End K B) (n : ℕ) (h : u ^ n = 0) :
    finrank K B ≤ n * finrank K (B ⧸ LinearMap.range u) := by
  have h1 := u.finrank_range_add_finrank_ker
  have h2 := (LinearMap.range u).finrank_quotient_add_finrank
  have h3 := kernel_powers u n
  rw [h, LinearMap.ker_zero, finrank_top] at h3
  rwa [show finrank K (B ⧸ LinearMap.range u) = finrank K (LinearMap.ker u) by omega]

end MomentTrace
end KSFinal
