import TriadEuler
import TriadBlocks

open Finset

namespace KSTriad

def extract (k : ℕ) : ℤ :=
  (∑ j ∈ range k, (-1 : ℤ)^j * (j+1) * (Nat.choose 87 (k-1-j) : ℤ)) * 4

def topData (q : ℕ) : Prop :=
  ∃ c : ℕ, q = 2 * c ∧ ∃ a b : Fin c → ℕ,
    (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
    (∀ i, extract (a i) = extract (b i)) ∧
    (∑ i, (a i + b i)) = 87

theorem euler_pairing {q : ℕ} (h : topData q) : Pairing 87 q := by
  obtain ⟨c,hc,a,b,ha,hb,hr,ht⟩ := h
  refine ⟨c,hc,a,b,ha,hb,?_,ht⟩
  intro i
  apply Int.ofNat_injective
  exact (euler_rank _ (ha i)).symm.trans ((hr i).trans (euler_rank _ (hb i)))

theorem strict {q d : ℕ} (hq : 3 ≤ q) (h : q ≤ 2*d)
    (htop : q = 2*d → topData q) : q+1 ≤ 2*d :=
  geometric_87 hq h (fun he => euler_pairing (htop he))

theorem all_slots {d : ℕ} (h : 87 ≤ 2*d)
    (htop : 87 = 2*d → topData 87) : 44 ≤ d := by
  have hd := strict (by decide) h htop
  omega

/-- One pair coalesced. In this even case strictness is essential. -/
theorem one_double {d : ℕ} (h : 86 ≤ 2*d)
    (htop : 86 = 2*d → topData 86) : 44 ≤ d := by
  have hd := strict (by decide) h htop
  omega

end KSTriad