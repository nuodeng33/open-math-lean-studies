module

public import RankCompetition.TR05.JetDuoFill
public import RankCompetition.TR05.JetDuoProduce

/-!
The two parts of a source can be counted independently at the two receivers.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Duo
open RankCompetition.TR05.Group Polynomial Circuit
variable {I A B : Type} {s d r a b : ℕ}

namespace Data
variable [Fintype I] {D : Data I} (H : D.Valid a b r) (ha : 2 ≤ a) (hab : a ≤ b)

def used (D : Data I) (a b : ℕ) (j : I) := a*b - (a-D.size j)*(b-D.size j)

def charge (D : Data I) (a b r : ℕ) (i : I) :=
  D.used a b (D.second i) + (r-D.size (D.second i)) + D.first (D.link i) + D.last i

include H

theorem Valid.pos_len (t : Key I) : 0 < D.len t := by
  unfold len
  split
  · exact (H.pos _).2
  exact (H.pos _).1

theorem Valid.sum_len : ∑ k, D.len k = r := by
  rw [Fintype.sum_prod_type,← H.count]
  exact sum_congr rfl (fun _ _ => by simp [len,size,add_comm])

theorem Valid.few : Fintype.card (Key I) < r := by
  rw [Fintype.card_prod,Fintype.card_bool,mul_comm]
  exact H.fewer

omit H [Fintype I] in
theorem room (D : Data I) (a b : ℕ) (j : I) :
    D.used a b j + (a-D.size j)*(b-D.size j) = a*b :=
  Nat.sub_add_cancel (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..))

theorem charge_le (i : I) : D.charge a b r i ≤ a*b := by
  have ht := H.capacity i
  have he := D.room a b (D.second i)
  unfold charge
  omega

include ha hab in
theorem load_one (i : I) :
    D.used a b i + (r-D.size i) + D.first i + D.last i =
      r + D.size i*(a+b-3) + 2 := by
  have hu : D.size i ≤ a := by have := H.widths i;omega
  have hv := hu.trans hab
  have hr : D.size i ≤ r := (single_le_sum (f:=D.size) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans_eq H.count
  have hd : D.first i+D.last i+2*D.size i=D.size i*D.size i+2 := by
    have he : D.first i + D.last i = (D.size i-1)^2+1 :=
      first_cost (H.pos i).1 (H.pos i).2
    have h₁ : 0 < D.size i := Nat.add_pos_left (H.pos i).1 _
    rw [he]
    have ht : D.size i-1+1=D.size i := by omega
    nlinarith only [ht,congrArg (fun t => t*t) ht]
  have h₁ := congrArg (fun v => v*(b-D.size i)) (Nat.add_sub_of_le hu)
  have h₂ := congrArg (fun v => a*v) (Nat.add_sub_of_le hv)
  have h₃ := congrArg (fun v => D.size i*v) (Nat.add_sub_of_le hv)
  have h₄ := congrArg (fun v => D.size i*v) (show a+b-3+3=a+b by omega)
  nlinarith only [h₁,h₂,h₃,h₄,Nat.add_sub_of_le hr,hd,D.room a b i]

include ha hab in
theorem global_load : (∑ i, D.charge a b r i) =
    r*(Fintype.card I+(a+b-3)) + Fintype.card (Key I) := by
  have he := sum_congr (s₁:=univ) rfl (fun i _ => load_one H ha hab i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_add_distrib,sum_const,sum_const,card_univ,← sum_mul,H.count] at he
  have ht : (∑ i, (D.used a b (D.second i) + (r-D.size (D.second i)))) =
      ∑ i, (D.used a b i + (r-D.size i)) :=
    Equiv.sum_comp (D.link.trans D.f) (fun j => D.used a b j + (r-D.size j))
  unfold charge
  rw [sum_add_distrib,sum_add_distrib,ht,Equiv.sum_comp D.link (D.first),
    sum_add_distrib,he,Fintype.card_prod,Fintype.card_bool,smul_eq_mul,smul_eq_mul]
  ring

end Data

end Duo

end RankCompetition.TR05.Jet
