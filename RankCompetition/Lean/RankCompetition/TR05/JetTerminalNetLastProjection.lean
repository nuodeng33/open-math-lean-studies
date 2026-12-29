module

public import RankCompetition.TR05.JetTerminalNetLastBudget

/-!
The angular residual is determined by the total size of a window. A possible
one-coordinate decrease in the terminal width is paid from the passive labels.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Window

variable {A B C r G H M R p u : ℕ}

variable {I : Type} [Fintype I] (D : Net I) (i : I)

omit [Fintype I] in
theorem cost_sum (hb : ∀ j, D.n j + 2 ≤ B) (hf : (D.F i).card = G) :
    D.cost B i + (∑ j ∈ D.F i, D.n j) = G*(B-1) := by
  have h (j : I) : B - D.n j - 1 + D.n j = B-1 := by have := hb j; omega
  rw [Net.cost, ← sum_add_distrib]
  simp only [h, sum_const, hf, smul_eq_mul]

theorem reserve (hc : ∑ j, D.n j = r)
    (ho : i ∉ D.F i) (hf : D.f i ∉ D.F i) (hd : D.f i ≠ i)
    (hw : D.n i + D.n (D.f i) + (∑ j ∈ D.F i, D.n j) = R)
    (hr : r=R+M) :
    (∑ j ∈ (D.keep i)ᶜ, D.n j) = M := by
  have h := sum_add_sum_compl (D.keep i) D.n
  have ht : (∑ j ∈ D.keep i, D.n j) = R := by
    rw [Net.keep, sum_insert (by simp [ho,Ne.symm hd]), sum_insert hf, ← add_assoc]
    exact hw
  rw [ht,hc] at h
  omega

omit [Fintype I] in
theorem projection (hg : 1 ≤ G) (hf : (D.F i).card = G) (hb : ∀ j, D.n j+2 ≤ B)
    (hn : ∀ j k, D.n j ≤ D.n k+1)
    (hc : D.n i = D.rem B i + D.cost B i + 1)
    (ha : 2 ≤ G ∨ (∀ j k, D.n j=D.n k) ∨ (D.n i ≤ M ∧ 0 < u)) :
    B-D.n (D.f i) = D.width B i ∨
      (B-D.n (D.f i) = D.width B i+1 ∧ D.n i ≤ M ∧ 0 < u) := by
  let k := B-D.n (D.f i)
  have hk : 2 ≤ k := by have := hb (D.f i); unfold k; omega
  have hlow (m : ℕ) (hm : ∀ j, m ≤ B-D.n j-1) :
      G*m ≤ D.cost B i := by
    have h := sum_le_sum (s:=D.F i) (fun j _ => hm j)
    rw [sum_const,hf,smul_eq_mul] at h
    exact h
  have h₁ := hlow 1 (by intro j;have := hb j;omega)
  have h₂ := hlow (k-2) (by intro j;have := hn j (D.f i);unfold k;omega)
  rw [mul_one] at h₁
  have hw : D.width B i = min k (D.cost B i+1) := by unfold Net.width k; omega
  change k = _ ∨ k = _ ∧ _
  rcases ha with h|h|h
  · have := Nat.mul_le_mul_right (k-2) h
    left
    omega
  · have ht := hlow (k-1) (by intro j;rw [h j (D.f i)])
    have := Nat.mul_le_mul_right (k-1) hg
    rw [one_mul] at this
    left
    omega
  · have := Nat.mul_le_mul_right (k-2) hg
    rw [one_mul] at this
    omega

theorem cut {n k l w v : ℕ} (hn : 0 < n) (hr : k = v+u+1)
    (h : k = w ∨ (k=w+1 ∧ n≤M ∧ 0<u))
    (ht : n*v+1+M ≤ k*l) :
    v < w ∧ n*v+1 ≤ w*l := by
  rcases h with rfl|⟨he,hm,hu⟩
  · omega
  refine ⟨by omega, ?_⟩
  rcases le_total l M with h|h
  · rw [he,add_mul,one_mul] at ht
    omega
  have hw : v+1 ≤ w := by omega
  have hh := Nat.mul_le_mul hw (hm.trans h)
  rw [add_mul,one_mul,mul_comm v] at hh
  omega

end Window

end RankCompetition.TR05.Jet.Terminal
