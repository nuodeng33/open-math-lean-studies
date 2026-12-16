import ParitySegment
import MAISO8.Length827Bridge

/-! Physical real plane, no rationality assumption on the initial
    coordinates. Soundness of the donor's integer Farkas witnesses. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Plane
open Length827Trap

abbrev W := ℝ × ℝ
def lin (a : Vec) (w : W) : ℝ :=
    1000000*((a.x:ℝ)*w.1+(a.y:ℝ)*w.2)+a.z
def weak (hs : List Vec) (w : W) := ∀ a ∈ hs, 0 ≤ lin a w
def strong (hs : List Vec) (w : W) := ∀ a ∈ hs, 0 < lin a w

theorem cramer {a b g : Vec} {w : W} (ha : 0 ≤ lin a w)
    (hb : 0 ≤ lin b w) (ok : pairOK a b g = true) : 0 < lin g w := by
  simp only [pairOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hd, he⟩, hf⟩, hc⟩ := ok
  have id : (det a b:ℝ) * lin g w = (det g b:ℝ) * lin a w + (det a g:ℝ) * lin b w +
      ((det a b:ℝ) * g.z - ((det g b:ℝ) * a.z + (det a g:ℝ) * b.z)) := by
    unfold det lin;push_cast;ring
  apply pos_of_mul_pos_right _ (Int.cast_nonneg.mpr hd.le : (0:ℝ) ≤ det a b)
  rw [id]
  exact add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg (Int.cast_nonneg.mpr he) ha) (mul_nonneg (Int.cast_nonneg.mpr hf) hb))
    (sub_pos.mpr (by exact_mod_cast hc))

theorem certified {hs gs : List Vec} {w : W} {ks : List ℕ}
    (hi : weak hs w) (ok : verify hs gs ks = true) : strong gs w := by
  induction gs generalizing ks with
  | nil => simp [strong]
  | cons g gs ih =>
    cases ks with
    | nil => contradiction
    | cons k ks =>
      rw [verify] at ok
      split at ok
      · rename_i a b ea eb
        obtain ⟨h, t⟩ := (Bool.and_eq_true ..).mp ok
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hm
        · exact cramer (hi _ (List.mem_of_getElem? ea)) (hi _ (List.mem_of_getElem? eb)) h
        · exact ih t f hm
      · contradiction

def polygon (b : Bool) := {w : W | weak (region b) w}
def core (b : Bool) := {w : W | strong (region b) w}

theorem relation (a : Vec) (w : W) : lin (opposite a) w = - lin a w := by
  simp [opposite,lin];ring

theorem outer {b : Bool} {w : W} (h : w ∈ polygon b) : ‖w‖ < 1 := by
  let box : List Vec := [⟨1,0,1000000⟩,⟨-1,0,1000000⟩,⟨0,1,1000000⟩,⟨0,-1,1000000⟩]
  have ok : verify (region b) box (if b then [136,25,5,113] else [119,6,1,42]) = true := by
    unfold box;cases b <;> decide +kernel
  have s := certified h ok
  simp only [strong,box,List.mem_cons,List.not_mem_nil,or_false] at s
  have a := s _ (.inl rfl)
  have c := s _ (.inr (.inl rfl))
  have d := s _ (.inr (.inr (.inl rfl)))
  have e := s _ (.inr (.inr (.inr rfl)))
  simp only [Prod.norm_def,Real.norm_eq_abs,max_lt_iff,abs_lt]
  norm_num [lin] at a c d e
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem bounded (b : Bool) : IsCompact (polygon b) := by
  have hc : IsClosed (polygon b) := by
    rw [show polygon b = ⋂ a ∈ region b, {w : W | 0 ≤ lin a w} by
      ext; simp only [polygon,Set.mem_setOf_eq,weak,Set.mem_iInter]]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_le continuous_const (show Continuous (lin a) by unfold lin;fun_prop)
  apply (isCompact_closedBall (0:W) 1).of_isClosed_subset hc
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (outer hx).le

theorem core_open (b : Bool) : IsOpen (core b) := by
  classical
  rw [show core b = ⋂ a ∈ (region b).toFinset, {w : W | 0 < lin a w} by
    ext; simp only [core,Set.mem_setOf_eq,strong,Set.mem_iInter,List.mem_toFinset]]
  exact isOpen_biInter_finset fun a _ =>
    isOpen_lt continuous_const (show Continuous (lin a) by unfold lin;fun_prop)

theorem core_exists (b : Bool) : Set.Nonempty (core b) := by
  obtain ⟨p,hp,h⟩ := interior b
  refine ⟨((p.x:ℝ)/(1000000*p.z),(p.y:ℝ)/(1000000*p.z)),?_⟩
  intro a ha
  have hx : (0:ℝ) < p.z := Int.cast_pos.mpr hp
  apply pos_of_mul_pos_right _ hx.le
  have h0 : 0 < ((val a p):ℝ) := Int.cast_pos.mpr (h a ha)
  apply h0.trans_eq
  simp only [lin,val]
  push_cast
  field_simp

end MAIS.CoinLine.Parity.Plane
