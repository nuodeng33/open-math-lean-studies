module

public import RankCompetition.TR05.JetClusterMidOddSingle
public import RankCompetition.TR05.JetClusterMidOddQuota

/-!
Disjoint intervals of high receivers for the packets that do not have
a low receiver. Each of their pieces occupies one position.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidOdd

variable {A q s : ℕ}

def start (A s k i : ℕ) := A-s+k*(i-2*(A-s))

def band (n k : ℕ) (p : Packet) (j : Fin A) :=
  if n ≤ j.val ∧ j.val < n+k then part p k (j.val-n) else Packet.empty

def spread (A s k : ℕ) (p : Packet) : Flights A :=
  fun i j =>
    if A-s ≤ i.val ∧ i.val<s then
      if i.val < 2*(A-s) then one (i.val-(A-s)) p j
      else band (start A s k i.val) k p j
    else Packet.empty

variable {k n : ℕ}

theorem band_sum (p : Packet) (f : Packet → ℕ) (hf : f Packet.empty = 0) (hn : n+k ≤ A) :
    (∑ j : Fin A, f (band n k p j)) = ∑ u : Fin k, f (part p k u.val) := by
  have he (j : Fin A) : f (band n k p j) =
      if n ≤ j.val ∧ j.val < n+k then f (part p k (j.val-n)) else 0 := by
    unfold band
    split <;> first | rfl | exact hf
  rw [sum_congr rfl (fun j _ => he j),← sum_filter]
  symm
  refine sum_bij (fun u _ => (⟨n+u.val,by omega⟩ : Fin A)) ?_ ?_ ?_ ?_
  · intro u _
    exact mem_filter.mpr ⟨mem_univ _,Nat.le_add_right ..,Nat.add_lt_add_left u.isLt n⟩
  · intro u _ v _ huv
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val huv))
  · intro j hj
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hj
    exact ⟨⟨j.val-n,by omega⟩,mem_univ _,Fin.ext (Nat.add_sub_of_le h₁)⟩
  · intro u _
    simp

theorem ends {p : Packet} (E : Enough A q s p k) (i : Fin A)
    (hi : i.val<s) (hl : 2*(A-s) ≤ i.val) :
    start A s k i.val + k ≤ 2*(A-s) := by
  have h : i.val-2*(A-s)+1 ≤ 3*s-2*A := by omega
  have ht := (Nat.mul_le_mul_left k h).trans E.fit
  rw [Nat.mul_succ] at ht
  unfold start
  omega

theorem spread_high (H : Bounds A q s) (h : 2*A < 3*s)
    {p : Packet} (hp : p.Good A q s) (E : Enough A q s p k)
    (i : Fin A) (hl : A-s ≤ i.val) (ht : i.val<s) :
    sent (spread A s k p) i = q+1 ∧ s ≤ saved (spread A s k p) i + 2 := by
  simp only [sent,saved,spread,ite_eq_left (And.intro hl ht)]
  by_cases hm : i.val < 2*(A-s)
  · have hi : i.val-(A-s) < A := by omega
    simp only [ite_eq_left hm,one_sum _ (show Packet.empty.mass=0 from rfl) hi,
      one_sum _ (show Packet.empty.gain=0 from rfl) hi]
    exact ⟨hp.full,hp.covers⟩
  have hv := (hp.small h).1
  have he := ends E i ht (not_lt.mp hm)
  have := H.pos
  have hz : start A s k i.val+k ≤ A := by omega
  simp only [ite_eq_right hm,band_sum p Packet.mass rfl hz,
    band_sum p Packet.gain rfl hz,part_mass p hv E.pos,part_gain p hv E.pos]
  exact ⟨hp.full,hp.covers⟩

end RankCompetition.TR05.Jet.Cluster.MidOdd
