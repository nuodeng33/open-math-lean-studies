module

public import RankCompetition.TR05.JetTerminalViews
public import RankCompetition.TR05.JetCircuitSeparation

/-!
The initial row tickets span the low coordinates. The surviving simultaneous columns span the rest.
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
variable {s j v : ℕ} {z y w : Seed (Fin a) B} {M : Desk (Fin a) B N}
   (h : View N s j u v z y w M) {ha : 0<a}
   (hy : ∀ p<s, upto (dx y) p = basisPoint (early ha 0 p))

include h hy in
theorem View.pay (t : Fin a → ℝ) (ht : ∀ x : Fin a, s ≤ x.val → t x = 0)
    (q : Fin N) : (outer t (basisPoint q),0) ∈ M := by
  have hs (x : Fin a) : (t x • unitCell x q,(0 : Grid (Fin a) B)) ∈ M := by
    by_cases hx : x.val<s
    · have e : early ha 0 x.val = x := by
        apply Fin.ext
        simp only [early,zero_add,Nat.mod_eq_of_lt x.isLt]
      have hu := M.smul_mem (t x) (h.ticket x.val hx q)
      rwa [stamp,hy _ hx,e,at_cell,Prod.smul_mk,smul_zero] at hu
    rw [ht x (by omega),zero_smul]
    exact M.zero_mem
  have he : (outer t (basisPoint q),(0 : Grid (Fin a) B)) =
      ∑ x : Fin a, (t x • unitCell x q,(0 : Grid (Fin a) B)) := by
    apply Prod.ext
    · funext p
      simp only [Prod.fst_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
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

theorem View.simple (h : View N s j 0 v z y w M) : front M = ⊤ := by
  refine top_unique fun x _ => ?_
  exact ⟨(x,0),h.fill rfl _,rfl⟩

include h hy
variable (hu : 0<u) (h₀ : ∀ x : Fin a, s ≤ x.val → upto (dx z) (N-1) x = 0)
include hu h₀

theorem View.arrive (p : ℕ) (hp : p<N) (q : Fin N) :
    stamp z p q ∈ front M := by
  by_cases e : p+q.val<N
  · exact ⟨_,h.whole hu p q e,rfl⟩
  let t : Fin N := ⟨p+q.val-(N-1),by omega⟩
  have hd : stamp z p q - stamp z (N-1) t ∈ front M :=
    ⟨_,h.cut hu p q t hp (by unfold t; simp;omega),rfl⟩
  have ht : stamp z (N-1) t ∈ front M := ⟨_,h.pay hy _ h₀ t,rfl⟩
  exact ((front M).sub_mem_iff_left ht).mp hd

theorem View.full (hz : ∀ x : Fin a, s≤x.val → ∃ p<N,
    ∀ x' : Fin a, s≤x'.val → upto (dx z) p x'=basisPoint x x') : front M = ⊤ := by
  have cells (x : Fin a) (q : Fin N) : unitCell x q ∈ front M := by
    rw [← at_cell]
    by_cases hx : s≤x.val
    · obtain ⟨p,hp,he⟩ := hz x hx
      have hv : outer (basisPoint x-upto (dx z) p) (basisPoint q) ∈ front M := by
        exact ⟨_,h.pay hy _ (fun l hl => by rw [Pi.sub_apply,he l hl,sub_self]) q,rfl⟩
      have eq : outer (basisPoint x-upto (dx z) p) (basisPoint q) =
          outer (basisPoint x) (basisPoint q) - stamp z p q := by
        funext w
        simp [outer,stamp,sub_mul]
      rw [eq] at hv
      exact ((front M).sub_mem_iff_left (h.arrive hy hu h₀ p hp q)).mp hv
    refine ⟨_,h.pay hy _ ?_ q,rfl⟩
    intro l hl
    have hl' : l ≠ x := by rintro rfl;omega
    simp [basisPoint,hl']
  refine top_unique fun x _ => ?_
  have e : x = ∑ p : Fin a × Fin N, x p • unitCell p.1 p.2 := by
    funext p
    simp [unitCell,Finset.sum_apply,Pi.single_apply]
  rw [e]
  exact (front M).sum_mem fun p _ => (front M).smul_mem _ (cells _ _)

end Terminal

end RankCompetition.TR05.Jet
