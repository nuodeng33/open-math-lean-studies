import Mathlib.Data.Nat.Prime.Int
import FermatTateAnchor
import FermatTateTensor

namespace FermatTate
noncomputable section

theorem aligned_five (t x : Fin 6 → ℤ)
    (h : ∀ k, x k = x 0) (hx : ¬ 5 ∣ x 0)
    (hs : 5 ∣ ∑ k, t k * x k) :
    5 ∣ ∑ k, t k := by
  have eq : (∑ k, t k * x k) = (∑ k, t k)*x 0 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by rw [h i])
  rw [eq] at hs
  exact ((show Prime (5:ℤ) from Int.prime_ofNat_iff.mpr (by decide)).dvd_or_dvd hs).resolve_right hx

theorem two_digits (t a : Fin 6 → ℤ) (ht : ∀ k, Sign (t k))
    (ha : ∀ k, Sign (a k)) (hz : 5 ∣ ∑ k, t k)
    (u D : ℤ) (hd : D ≠ 0)
    (h : D*4 ∣ ∑ k, t k*(2*u + D*(1-a k))) :
    4 ∣ (∑ k, a k) - 6 := by
  have hs : (∑ k, t k) = 0 := by have h1 := sum_sign t ht; omega
  have eq : (∑ k, t k*(2*u+D*(1-a k))) = D * ∑ k, t k*(1-a k) := by
    calc
      _ = (∑ k, t k)*(2*u) + D * ∑ k, t k*(1-a k) := by
          rw [Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [hs,zero_mul,zero_add]
  rw [eq,mul_dvd_mul_iff_left hd] at h
  have h' : 4 ∣ ∑ k, (t k*(1-a k) - (1-a k)) := by
    apply Finset.dvd_sum
    intro k _
    rcases ht k with e | e <;> rcases ha k with f | f <;>
      norm_num [e,f]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib] at h'
  norm_num at h'
  omega


def Oriented : Prop :=
  ∃ (n : ℕ) (j : Fin n) (L : Fin n → Fin 6 → ℕ) (t a g : Fin 6 → ℤ)
    (u D : ℤ) (M : Type) (_ : AddCommGroup M) (_ : IsAddTorsionFree M)
    (σ : M →+ M) (f : (Fin n → ℕ) → ℤ → ℤ → ℤ → M) (z : M),
    (∀ k, Sign (t k)) ∧ (∀ k, Sign (a k)) ∧ (∀ k, Sign (g k)) ∧
    Probe L (fun k => t k*a k*g k) ∧ ¬ 5 ∣ (L j 0 : ℤ) ∧
    (5 ∣ ∑ k, t k * L j k) ∧ D ≠ 0 ∧
    (D*4 ∣ ∑ k, t k * (2*u + D*(1-a k))) ∧
    ((∃ k, g k ≠ 1) → 3 ∣ ∑ k, t k*g k) ∧
    Function.Involutive σ ∧
    ((∃ k, g k ≠ 1) → ∀ x y, Sign x → Sign y →
      f (fun i => L i 0) x y (-1) + σ (f (fun i => L i 0) x y 1) = 0) ∧
    (6:ℕ) • z = (∑ k, let r := f (fun i => L i k) (a k) (t k*g k) (t k)
      r - σ r) ∧ ¬ ∃ w, z = w - σ w

theorem no_oriented (h : Oriented) : False := by
  obtain ⟨n,j,L,t,a,g,u,D,M,instM,instT,σ,f,z,ht,ha,hg,hp,h5n,h5,hD,h2,
    h3,hi,hd,hz,hn⟩ := h
  have hs := all_digits L (fun k => t k*a k*g k)
    (fun k => ((ht k).mul (ha k)).mul (hg k)) hp
  have ht5 := aligned_five t (fun k => ↑(L j k))
    (fun k => by rw [(hs k).2 j]) h5n h5
  have ht4 := two_digits t a ht ha ht5 u D hD h2
  have ht3 : 3 ∣ ∑ k, t k*g k := by
    by_cases H : ∃ k, g k ≠ 1
    · exact h3 H
    · push Not at H
      have hsum : (∑ k, t k) = 0 := by have h := sum_sign t ht; omega
      simp [H,hsum]
  apply hn
  apply norm_at_anchor σ hi (f (fun i => L i 0)) t a g ht ha hg ht5 ht4 ht3
    (fun k => (hs k).1) hd
  rw [hz]
  apply Finset.sum_congr rfl
  intro k _
  have hl : (fun i => L i k) = (fun i => L i 0) := funext (hs k).2
  rw [hl]

end
end FermatTate
