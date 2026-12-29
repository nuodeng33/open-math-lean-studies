module

public import RankCompetition.TR05.JetTerminalNetView

/-!
A row pays independently on the complement of its reading set.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
namespace Net
variable {T : Type} [DecidableEq T]

def pad (s : T) : Aux A N →ₗ[ℝ] Board T A N :=
  LinearMap.single ℝ (fun _ => Aux A N) s

theorem pad_all [Fintype T] (u : Board T A N) :
    (∑ s, pad s (u s)) = u := by
  funext s
  simp [pad,Finset.sum_apply,Pi.single_apply]

theorem stock_grid (M : Study T (Fin a) B N) (s : T) (u : Aux (Fin a) N)
    (h : ∀ (x : Fin a) (p : Fin N), u (x,p) ≠ 0 → pad s (unitCell x p) ∈ front M) :
    pad s u ∈ front M := by
  have he : u = ∑ p : Fin a × Fin N, u p • unitCell p.1 p.2 := by
    funext p
    simp [unitCell,Finset.sum_apply,Pi.single_apply]
  rw [he,map_sum]
  apply (front M).sum_mem
  rintro ⟨x,p⟩ _
  rw [map_smul]
  by_cases ht : u (x,p)=0
  · simp [ht]
  exact (front M).smul_mem _ (h x p ht)

def Paid (M : Study T (Fin a) B N) (Q : T → Finset (Fin a)) : Prop :=
  ∀ s x, x ∉ Q s → ∀ q : Fin N, (pad s (unitCell x q),0) ∈ M

theorem Paid.side {M : Study T (Fin a) B N} {Q : T → Finset (Fin a)}
    (h : Paid M Q) (s : T) (t : Fin a → ℝ) (ht : ∀ x ∈ Q s, t x = 0)
    (q : Fin N) : (pad s (outer t (basisPoint q)),0) ∈ M := by
  have hs (x : Fin a) : (pad s (t x • unitCell x q),(0 : Grid (Fin a) B)) ∈ M := by
    by_cases hx : x ∈ Q s
    · simp [ht _ hx]
      exact M.zero_mem
    have hu := M.smul_mem (t x) (h s x hx q)
    rwa [Prod.smul_mk,smul_zero,← map_smul] at hu
  have he : (pad s (outer t (basisPoint q)),(0 : Grid (Fin a) B)) =
      ∑ x : Fin a, (pad s (t x • unitCell x q),(0 : Grid (Fin a) B)) := by
    apply Prod.ext
    · simp only [Prod.fst_sum,← map_sum]
      congr 1
      funext p
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [sum_eq_single p.1]
      · rcases p with ⟨i,l⟩
        simp [outer,basisPoint,unitCell,Pi.single_apply]
      · intro x _ hx
        have hn : p≠(x,q) := fun he => hx (congrArg Prod.fst he).symm
        simp [unitCell,hn]
      simp
    simp [Prod.snd_sum]
  rw [he]
  exact M.sum_mem (fun x _ => hs x)

variable [Fintype T] {M : Study T (Fin a) B N} {Q : T → Finset (Fin a)}
   (h : Paid M Q)
include h

theorem Paid.every (t : T → Fin a → ℝ) (ht : ∀ s, ∀ x ∈ Q s, t s x = 0)
    (q : Fin N) : ((fun s => outer (t s) (basisPoint q)),0) ∈ M := by
  have he := M.sum_mem (t:=univ) (fun s _ => h.side s (t s) (ht s) q)
  convert he using 1
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact (pad_all (fun s => outer (t s) (basisPoint q))).symm
  simp [Prod.snd_sum]

theorem Paid.uniform (t : Fin a → ℝ) (ht : ∀ s, ∀ x ∈ Q s, t x = 0)
    (q : Fin N) : ((fun _ => outer t (basisPoint q)),0) ∈ M :=
  h.every (fun _ => t) ht q

end Net

end Terminal

end RankCompetition.TR05.Jet
