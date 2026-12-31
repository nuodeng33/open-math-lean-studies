import MassBound

/-! The deck-labelled crossings of one planar loop have augmentation zero.
    A product of q such chains gives a vector divisible by the q-th power
    of the augmentation generator. -/
namespace MassCells
open Finset Polynomial
variable {N q : ℕ} {I B : Type*} [Fintype I] [Fintype B]

noncomputable def edge (s : B → ZMod N) (b : B → ℕ) : (ZMod N)[X] :=
  ∑ j, C (s j) * (X+1)^(b j)

theorem linear {s : B → ZMod N} (b : B → ℕ) (hs : ∑ j, s j = 0) :
    X ∣ edge s b := by
  rw [X_dvd_iff]
  change constantCoeff (edge s b) = 0
  rw [edge,map_sum]
  simp only [map_mul,map_pow,map_add,map_one]
  simpa using hs

theorem lifted (s : I → Fin q → B → ZMod N) (b : I → Fin q → B → ℕ)
    (a : I → (ZMod N)[X]) (hs : ∀ i k, ∑ j, s i k j = 0) :
    X^q ∣ ∑ i, a i * ∏ k, edge (s i k) (b i k) := by
  refine dvd_sum fun i _ => dvd_mul_of_dvd_right ?_ _
  have hh := prod_dvd_prod_of_dvd (s:=univ) (f:=fun _ : Fin q => (X : (ZMod N)[X]))
    (g:=fun k => edge (s i k) (b i k)) (fun k _ => linear (b i k) (hs i k))
  simpa only [prod_const,card_univ,Fintype.card_fin] using hh

theorem necessary (hn : 2 ≤ N)
    (s : I → Fin q → B → ZMod N) (b : I → Fin q → B → ℕ)
    (a : I → (ZMod N)[X]) (hs : ∀ i k, ∑ j, s i k j = 0)
    (P : (ZMod N)[X]) (h :
       MassBound.norm N + ((X+1)^N-1)*P =
         ∑ i, a i * ∏ k, edge (s i k) (b i k)) :
    N.Coprime q.factorial := by
  apply (MassBound.exactThreshold hn).mp
  exact ⟨P,h.symm ▸ lifted s b a hs⟩

end MassCells
