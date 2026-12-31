import SymCostOdd

namespace SymCost
open Finset

variable {h a r D k : ℕ}

def nearestOdd (h : ℕ) := if h%2=1 then h else h-1

theorem attains_top (hh : 0<h) (ha : a ≤ 2*h) (ht : IsTop h a) :
    room h a=room h (nearestOdd h) := by
  obtain ⟨ho,hd⟩ := top_value hh ha ht
  have he : a=nearestOdd h ∨ 2*h-a=nearestOdd h := by unfold nearestOdd;split <;> omega
  rcases he with e|e
  · rw [e]
  · rw [← e]
    apply Nat.eq_of_mul_eq_mul_left hh
    rw [room_product ha,room_product (by omega),Nat.sub_sub_self ha]
    ring

theorem elite_all (hh : 0<h) : Elite h (room h (nearestOdd h)) := by
  obtain ⟨m,hm,hbest⟩ := exists_max_image (range (2*h+1)) (room h) ⟨0,by simp⟩
  have ha : m ≤ 2*h := Nat.le_of_lt_succ (mem_range.mp hm)
  have hx (a : ℕ) (ha : a ≤ 2*h) (he : room h m=room h a) : IsTop h a := by
    intro i hi
    have hu := hbest i (mem_range.mpr (Nat.lt_succ_of_le hi))
    rw [he] at hu
    have hm := Nat.mul_le_mul_left h hu
    rw [room_product hi,room_product ha,Nat.mul_assoc,Nat.mul_assoc] at hm
    exact Nat.le_of_mul_le_mul_left hm (by decide)
  have e := attains_top hh ha (hx _ ha rfl)
  intro a hi
  rw [← e]
  exact ⟨hbest a (mem_range.mpr (Nat.lt_succ_of_le hi)),fun h =>
    (top_value hh hi (hx _ hi h.symm)).1⟩

def midVolume (h : ℕ) := (2*h-1).choose (h-1)
def midPower (h : ℕ) := (h-1).choose (h/2) * (h-1).choose (h/2)

theorem midpoint_card (hh : 0<h) : (2*h).choose h = 2*midVolume h := by
  apply Nat.eq_of_mul_eq_mul_right hh
  have he := Nat.add_one_mul_choose_eq (2*h-1) (h-1)
  rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel hh] at he
  rw [← he,midVolume]
  ring

theorem midpoint_value (hh : 0<h) : room h h = 2*h*midPower h := room_middle hh

theorem peak_grade (hh : 0<h) (ho : h%2=1) (w : Common (2*h) h r D k) :
    midVolume h*r ≤ D*midPower h ∧ (midVolume h*r=D*midPower h → D ≤ k) := by
  have hc := elite_all hh
  rw [nearestOdd,ite_eq_left ho,midpoint_value hh] at hc
  have hu := dimension_bound w rfl hc
  have e : 2*midVolume h*(2*h*r)=2*(2*h)*(midVolume h*r) := by ring
  have f : 2*D*(2*h*midPower h)=2*(2*h)*(D*midPower h) := by ring
  rw [midpoint_card hh,e,f] at hu
  refine ⟨Nat.le_of_mul_le_mul_left hu (by omega),fun he => ?_⟩
  apply saturated_grade w rfl hc
  rw [midpoint_card hh,e,f,he]

theorem peak_exact (hh : 0<h) (ho : h%2=1) (a : ℕ) :
    Nonempty (Common (2*h) h (a*midPower h) (a*midVolume h) (a*midVolume h)) ∧
    ∀ D k, Common (2*h) h (a*midPower h) D k →
       a*midVolume h ≤ D ∧ (D=a*midVolume h → a*midVolume h ≤ k) := by
  refine ⟨⟨assemble rfl hh ho (midpoint_value hh) (by rw [midpoint_card hh];ring)⟩,?_⟩
  intro D k w
  obtain ⟨hu,hv⟩ := peak_grade hh ho w
  have he : midVolume h*(a*midPower h) = a*midVolume h*midPower h := by ring
  rw [he] at hu hv
  have hp : 0 < midPower h := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  exact ⟨Nat.le_of_mul_le_mul_right hu hp,fun hd => hd ▸ hv (by rw [hd])⟩

end SymCost
