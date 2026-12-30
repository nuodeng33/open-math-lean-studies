import SlotPlanFill

namespace SlotPlan

def endpoint (rs : List Row) (a : ℤ) := max (a+tot front rs) (-a+tot back rs)

def width (rs : List Row) := tot (fun r => r.u+r.v) rs

inductive Pairing : List Row → List Row → ℤ → Prop where
 | nil : Pairing [] [] 0
 | add {r s : Row} {rs ss : List Row} {t k : ℤ} (e : s.c = r.c)
     (u : s.u+t = r.u) (v : s.v+t = r.v) (ht : 0 ≤ t)
     (h : Pairing rs ss k) : Pairing (r::rs) (s::ss) (t+k)

theorem rates {rs ss : List Row} {t : ℤ} (h : Pairing rs ss t) :
    tot front ss = tot front rs ∧ tot back ss = tot back rs + 2 * t ∧
    tot lo ss ≤ tot lo rs + t ∧ width ss + 2*t = width rs ∧ 0 ≤ t := by
  unfold width
  induction h with
  | nil => simp [tot]
  | @add r s rs ss t k e u v ht _ ih =>
    have fr : front s = front r := by unfold front; rw [e]
    have bk : back s = back r + 2*t := by unfold back mag; omega
    have ll : lo s ≤ lo r+t := by unfold lo; omega
    simp only [tot]
    omega

theorem shift {rs ss : List Row} {t : ℤ} (h : Pairing rs ss t) (a : ℤ) :
    endpoint ss (a+t) = endpoint rs a + t ∧ value ss (a+t) ≤ value rs a + t := by
  have b := rates h
  have q := sound (realized rs a)
  have k : Meets ss (a+t) (value rs a+t) := by
    unfold Meets at q ⊢
    omega
  obtain ⟨d,hd,u⟩ := fill k
  exact ⟨by unfold endpoint; omega,Int.le_trans (minimum u) hd⟩

theorem one_side {rs : List Row} (h : ∀ r ∈ rs, r.u = 0 ∨ r.v = 0) :
    tot front rs + tot back rs = 2 * tot lo rs := by
  induction rs with
  | nil => simp [tot]
  | cons r rs ih =>
    have b := single_side r (h r (by simp))
    have z := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    simp only [tot]
    omega

theorem match_level {rs : List Row} {a : ℤ} (h : ∀ r ∈ rs, r.u = 0 ∨ r.v = 0) :
    value rs a = endpoint rs a := by
  have z := one_side h
  have p := parity rs
  unfold value endpoint floorBound
  omega

end SlotPlan
