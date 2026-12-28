module

public import MatrixCertificates.MultiplicationLower

/-! Possible degrees through six products over an arbitrary field, with explicit addition chains. -/
@[expose] public section

namespace MultiplicationBudget.Spectra
open Polynomial

section
variable {K : Type*} [Field K]

theorem pad {V : Space K} {p : K[X]} {m n : ℕ}
    (prog : Computes V m p) (h : m ≤ n) : Computes V n p := by
  induction h with
  | refl => exact prog
  | step _ ih =>
    apply Computes.gate (V.zero_mem) (V.zero_mem)
    exact ih.linearImage (AlgHom.id K K[X]) _ (fun _ hv => Submodule.mem_sup_left hv)

theorem extend_product {E : Space K} {m : ℕ} {p : K[X]} (h : Computes E m p) :
    Computes E (m+1) (p*p) := by
  induction h with
  | finish hp =>
    exact .gate hp hp (.finish (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
  | gate hf hg _ ih => exact .gate hf hg ih

theorem doubled_degree {E : Space K} {n : ℕ} {p : K[X]} (h : Computes E n p) (k : ℕ) :
    Computes E (n+k) (p^(2^k)) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ,mul_two,pow_add]
    exact extend_product ih

theorem necessary {p : K[X]} {m : ℕ} (prog : Computes (inputs K) m p) (hm : m ≤ 6) :
    allowedSix (p.natDegree * 2^(6-m)) := by
  have h := degree_allowed_at_most_six (by omega : m+(6-m) ≤ 6)
    inputs_degree_le_one (doubled_degree prog (6-m))
  rwa [natDegree_pow,mul_comm] at h

abbrev Chain := List (ℕ × ℕ)

/-- Each step charges one product of two already held monomials. -/
def accepts (r : ℕ) (bs : List ℕ) : Chain → Bool
  | [] => decide (r ∈ bs)
  | (i,j)::t => decide (i ∈ bs ∧ j ∈ bs) && accepts r ((i+j)::bs) t

lemma accepts_sound {r : ℕ} {bs : List ℕ} {t : Chain} (h : accepts r bs t = true)
    {E : Space K} (hb : ∀ j ∈ bs, X^j ∈ E) : Computes E t.length (X^r) := by
  induction t generalizing bs E with
  | nil => exact .finish (hb r (by simpa [accepts] using h))
  | cons x t ih =>
    obtain ⟨i,j⟩ := x
    simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
    apply Computes.gate (hb i h.1.1) (hb j h.1.2)
    apply ih h.2
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [pow_add]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_left (hb _ ha)

def witness : ℕ → Chain
  | 2 => [(1,1)]
  | 3 => [(1,1),(2,1)]
  | 4 => [(1,1),(2,2)]
  | 5 => [(1,1),(2,1),(3,2)]
  | 6 => [(1,1),(2,1),(3,3)]
  | 7 => [(1,1),(2,1),(3,1),(4,3)]
  | 8 => [(1,1),(2,2),(4,4)]
  | 9 => [(1,1),(2,1),(3,3),(6,3)]
  | 10 => [(1,1),(2,1),(3,2),(5,5)]
  | 11 => [(1,1),(2,1),(3,1),(4,3),(7,4)]
  | 12 => [(1,1),(2,1),(3,3),(6,6)]
  | 13 => [(1,1),(2,1),(3,2),(5,3),(8,5)]
  | 14 => [(1,1),(2,1),(3,1),(4,3),(7,7)]
  | 15 => [(1,1),(2,1),(3,2),(5,5),(10,5)]
  | 16 => [(1,1),(2,2),(4,4),(8,8)]
  | 17 => [(1,1),(2,2),(4,4),(8,1),(9,8)]
  | 18 => [(1,1),(2,1),(3,3),(6,3),(9,9)]
  | 19 => [(1,1),(2,1),(3,1),(4,4),(8,3),(11,8)]
  | 20 => [(1,1),(2,1),(3,2),(5,5),(10,10)]
  | 21 => [(1,1),(2,1),(3,1),(4,3),(7,7),(14,7)]
  | 22 => [(1,1),(2,1),(3,1),(4,3),(7,4),(11,11)]
  | 23 => [(1,1),(2,1),(3,2),(5,5),(10,3),(13,10)]
  | 24 => [(1,1),(2,1),(3,3),(6,6),(12,12)]
  | 25 => [(1,1),(2,1),(3,2),(5,5),(10,5),(15,10)]
  | 26 => [(1,1),(2,1),(3,2),(5,3),(8,5),(13,13)]
  | 27 => [(1,1),(2,1),(3,3),(6,3),(9,9),(18,9)]
  | 28 => [(1,1),(2,1),(3,1),(4,3),(7,7),(14,14)]
  | 30 => [(1,1),(2,1),(3,2),(5,5),(10,5),(15,15)]
  | 32 => [(1,1),(2,2),(4,4),(8,8),(16,16)]
  | 33 => [(1,1),(2,2),(4,4),(8,8),(16,1),(17,16)]
  | 34 => [(1,1),(2,2),(4,4),(8,1),(9,8),(17,17)]
  | 36 => [(1,1),(2,1),(3,3),(6,3),(9,9),(18,18)]
  | 40 => [(1,1),(2,1),(3,2),(5,5),(10,10),(20,20)]
  | 48 => [(1,1),(2,1),(3,3),(6,6),(12,12),(24,24)]
  | 64 => [(1,1),(2,2),(4,4),(8,8),(16,16),(32,32)]
  | _ => []

def check (m r : ℕ) : Bool :=
  decide ((witness r).length ≤ m) && accepts r [0,1] (witness r)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem table : ∀ (m : Fin 7) (r : Fin 65),
    allowedSix (r.val * 2^(6-m.val)) → check m.val r.val = true := by
  decide +kernel

lemma possible_le {r : ℕ} (h : allowedSix r) : r ≤ 64 := by
  simp [allowedSix] at h
  omega

theorem suffices_power {m r : ℕ} (hm : m ≤ 6) (hr : allowedSix (r * 2^(6-m))) :
    Computes (inputs K) m (X^r) := by
  have le : r ≤ r * 2^(6-m) := Nat.le_mul_of_pos_right _ (by positivity)
  have rle : r < 65 := Nat.lt_succ_of_le (le.trans (possible_le hr))
  have h : check m r = true := table ⟨m,by omega⟩ ⟨r,rle⟩ hr
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have hp : Computes (inputs K) (witness r).length (X^r) := by
    apply accepts_sound h.2
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl <;> apply Submodule.subset_span <;> simp
  exact pad hp h.1

/-- Arbitrary intermediate growth and cancellations are permitted on the left. -/
theorem possible_iff (K : Type*) [Field K] {m r : ℕ} (hm : m ≤ 6) :
    (∃ p : K[X], p.natDegree = r ∧ ∃ k ≤ m, Computes (inputs K) k p) ↔
      allowedSix (r * 2^(6-m)) := by
  constructor
  · rintro ⟨p,rfl,k,hk,hp⟩
    exact necessary (pad hp hk) hm
  · exact fun h => ⟨X^r,natDegree_X_pow r,m,le_rfl,suffices_power hm h⟩

end

end MultiplicationBudget.Spectra
