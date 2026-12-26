module

public import RankCompetition.NR01.TransferOddLinks
public import RankCompetition.NR01.TransferArcPosition

/-! Every row needs a positive contributor at its antipodal
column whose row and column sites cannot be joined by tight
non-antipodal entries of that term. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.OddPower
open Diagonals

variable {n r : ℕ} {i j : Fin n}

def diameter (i j : Fin n) := upperSite (i,j) - lowerSite (i,j) = n

lemma opposite_exists (ho : Odd n) (i : Fin n) : ∃ j : Fin n, diameter i j := by
  obtain ⟨m,hm⟩ := ho
  by_cases h : 2*i.val+1 < n
  · exact ⟨⟨i.val+m+1,by omega⟩,by unfold diameter upperSite lowerSite;simp only;omega⟩
  exact ⟨⟨i.val-m,by omega⟩,by unfold diameter upperSite lowerSite;simp only;omega⟩

lemma on_circle (i j : Fin n) :
    slack n i j = cos (theta n) - cos (((upperSite (i,j) - lowerSite (i,j) : ℕ):ℝ)*theta n) := by
  rw [Arc.raw_angle (i,j),Arc.angle,Nat.cast_sub (Arc.bounds _).1.le]

lemma maximum (ho : Odd n) (h : diameter i j) :
    slack n i j = cos (theta n)+1 := by
  rw [on_circle]
  unfold diameter at h
  rw [h,full_turn ho.pos,cos_pi,sub_neg_eq_add]

lemma diametric_neg (ho : Odd n) (hn : 3 ≤ n) (h : diameter i j) :
    companion n i j < 0 := by
  have hh : cos (theta n) < 1 := by
    simpa only [cos_zero] using cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (by linarith [Odd.Gon.theta_lt hn,pi_pos] : theta n ≤ π) (positive_step ho.pos)
  rw [companion,maximum ho h]
  linarith

lemma ordinary_pos (ho : Odd n) (hn : 3 ≤ n) (h : ¬diameter i j) :
    0 < companion n i j := by
  let d := upperSite (i,j) - lowerSite (i,j)
  have hd : d ≤ n-2 ∨ n+2 ≤ d ∧ d ≤ 2*n := by
    obtain ⟨m,hm⟩ := ho
    unfold diameter upperSite lowerSite at h
    unfold d upperSite lowerSite
    simp only at h ⊢
    omega
  have hθ := positive_step ho.pos
  have hh (k : ℕ) (hk : k ≤ n-2) : -cos (theta n) < cos ((k:ℝ)*theta n) := by
    have he : (k:ℝ)+1 < n := by exact_mod_cast (show k+1<n by omega)
    have ht : (k:ℝ)*theta n < π-theta n := by
      linarith [mul_lt_mul_of_pos_right he hθ,full_turn ho.pos]
    rw [← cos_pi_sub]
    exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) ht
  have hu : -cos (theta n) < cos ((d:ℝ)*theta n) := by
    rcases hd with h|⟨h,h'⟩
    · exact hh _ h
    have he : ((2*n-d : ℕ) : ℝ)*theta n = 2*π-(d:ℝ)*theta n := by
      rw [Nat.cast_sub h']
      push_cast
      linear_combination 2*full_turn ho.pos
    have hp := hh (2*n-d) (by omega)
    rwa [he,cos_two_pi_sub] at hp
  rw [companion,on_circle]
  unfold d at hu
  linarith

lemma companion_positive (ho : Odd n) (hn : 3 ≤ n) (i j : Fin n) :
    0 < companion n i j ↔ ¬diameter i j :=
  ⟨fun h e => h.not_ge (diametric_neg ho hn e).le,ordinary_pos ho hn⟩

theorem disconnected (ho : Odd n) (hn : 3 ≤ n)
    {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}
    (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (h : diameter i j) : ∃ k, 0 < u i k * v k j ∧ ¬Linked (fun x => u x k) (v k) i j := by
  have hp : 0 < slack n i j := by
    rw [maximum ho h]
    exact add_pos (Odd.Gon.cos_pos hn) zero_lt_one
  obtain ⟨k,hk,hne⟩ := negative_missing ho (fun k => u i k*v k j)
    (fun k => mul_nonneg (hu _ _) (hv _ _)) (he i j) hp (diametric_neg ho hn h).le
  exact ⟨k,hk,fun h' => hne (h'.negative ho)⟩

end RankCompetition.NR01.Transfer.OddPower
