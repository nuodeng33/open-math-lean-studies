import KSFinalRjTight

namespace KSFinal
noncomputable section
namespace RamifiedJet
open PowerSeries

variable {K V : Type*} [Field K] {E H e q D : ℕ}

theorem standard_exact (Y : Test K V E H) :
    Seen (standard E H) Y = Y.trueLabels :=
  seen_exact Y (standard_pos _ _) (standard_hits _ _) (standard_safe _ _)

theorem standard_required {M : Menu} (hp : Positive M) (hH : 0 < H)
    (hw : Seen M (witness K E H) = (witness K E H).trueLabels)
    (hc : Cutoff M (E*H)) {e q : ℕ} (he : (e,q) ∈ standard E H) :
    ∃ r, (e,r) ∈ M ∧ q ≤ r := by
  have hq : q = e*H := he.2
  rw [hq]
  exact top_forced hp (hits_of_exact hH hw) (safe_of_exact hw) hc hH he.1

theorem minimum_cap {M : Menu} {n : ℕ} (hp : Positive M) (hH : 0 < H) (hE : 0 < E)
    (hw : Seen M (witness K E H) = (witness K E H).trueLabels)
    (hc : Cutoff M n) : E*H ≤ n := by
  obtain ⟨e,q,hm,hd⟩ := hits_of_exact hH hw _ hE le_rfl
  have hle := Nat.le_of_dvd (hp _ _ hm) hd
  exact (Nat.mul_le_mul_right H hle).trans ((safe_of_exact hw _ _ hm).trans (hc _ _ hm))

theorem universal_cutoff (K : Type*) [Field K] {n : ℕ}
    (hH : 0 < H) (hE : 0 < E) :
    (∃ M : Menu, Positive M ∧ Cutoff M n ∧
      ∀ Y : Test K ℕ E H, Seen M Y = Y.trueLabels) ↔ E*H ≤ n := by
  constructor
  · rintro ⟨M,hp,hc,hw⟩
    exact minimum_cap hp hH hE (hw (witness K E H)) hc
  · intro hn
    exact ⟨standard E H, standard_pos _ _,fun e q hm =>
      (standard_cap E H e q hm).trans hn, standard_exact⟩

end RamifiedJet
end
end KSFinal
