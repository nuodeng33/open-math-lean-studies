import FermatLaneTranslateAll

namespace FermatLane

def pack (xs : List ℕ) := (xs.map unit).sum

def Mass (xs : List ℕ) (k : ℕ) : ℕ :=
  (xs.map (fun a => k*a%110)).sum

def Admissible (xs : List ℕ) : Prop :=
  (∀ a ∈ xs, 0 < a ∧ a < 110) ∧
    ∀ k : ℕ, k < 110 → Nat.gcd k 110 = 1 → Mass xs k = 55*xs.length

theorem translate_list {xs : List ℕ} (h : ∀ a ∈ xs, 0 < a ∧ a < 110) (k : ℕ) :
    evaluate (height k) (pack xs) = (Mass xs k : ℤ) - 55*xs.length := by
  induction xs with
  | nil => simp [Mass,pack]
  | cons x xs ih =>
    obtain ⟨hx,hl⟩ := h x List.mem_cons_self
    have hh : height k (x%110) = (↑(k*x%110) : ℤ) - 55 := by
      simp [height,Nat.mod_eq_of_lt hl,Nat.ne_of_gt hx]
    have em : pack (x::xs) = unit x + pack xs := by simp [pack]
    have en : Mass (x::xs) k = k*x%110 + Mass xs k := by simp [Mass]
    rw [em,map_add,evaluate_at,hh,ih (fun a ha => h a (List.mem_cons_of_mem x ha)),
      en,List.length_cons]
    omega

theorem list_balanced {xs : List ℕ} (h : Admissible xs) : Balanced (pack xs) := by
  intro k hk hg
  rw [translate_list h.1 k,h.2 k hk hg]
  omega

theorem list_class {xs : List ℕ} (h : Admissible xs) :
    pack xs - parity (pack xs) • seed ∈ base := subtract_bit (list_balanced h)

end FermatLane
