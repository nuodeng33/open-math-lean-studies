module

public import RankCompetition.TR05.RadixMask

/-!
The certificate stores one natural per output row. Recombination
uses its base-p digits as multipliers. The radix used for packing the
matrix columns is a separate power of two.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.TR05.Radix.Residue

variable {h k m b p M B : ℕ} {z : ℕ → ℝ}

def mix (p : ℕ) : List Word → ℕ → Word
  | [],_ => zero
  | w::ws,c => plus (scale (c%p) w) (mix p ws (c/p))

theorem mix_sound {rows : List Word} (h : ∀ w ∈ rows, Spells B z w 0)
    (p c : ℕ) : Spells B z (mix p rows c) 0 := by
  induction rows generalizing c with
  | nil => exact Spells.nil
  | cons w ws ih =>
    have he := ((h _ (List.mem_cons_self ..)).mul (c%p)).add
      (ih (fun v hv => h _ (List.mem_cons_of_mem w hv)) (c/p))
    simp only [mul_zero,zero_add] at he
    exact he

def test (b p M m : ℕ) (rows : List Word) (i c : ℕ) : Bool :=
  let B := 2^b
  let y := mix p rows c
  let q := (y.bits - B^i)/p
  decide (y.size < B) && (y.bits == B^i + p*q) && ((q &&& mask B M m) == q)

def checked (b p M m : ℕ) (rows : List Word) (cert : List ℕ) : Bool :=
  decide (1 < p) && decide (p*M+1 < 2^b) && decide (m ≤ cert.length) &&
    cert.zipIdx.all (fun u => test b p M m rows u.2 u.1)

theorem sound {rows : List Word} {cert : List ℕ} (h : ∀ w ∈ rows, Spells (2^b) z w 0)
    (hz : ∀ i, m ≤ i → z i = 0) (ok : checked b p M m rows cert = true) :
    ∀ i < m, z i = 0 := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨hp,hm⟩,hl⟩,ha⟩ := ok
  let y (i : Fin m) := mix p rows (cert.get ⟨i.val, i.isLt.trans_le hl⟩)
  have ht (i : Fin m) : (y i).size < 2^b ∧
      ∃ q, (y i).bits = (2^b)^i.val + p*q ∧ q &&& mask (2^b) M m = q := by
    have hi := i.isLt.trans_le hl
    have he : (cert[i.val],i.val) ∈ cert.zipIdx :=
      List.mem_iff_getElem.mpr ⟨i.val,by simpa using hi,by simp⟩
    have hh := ha _ he
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
    exact ⟨hh.1.1,_,hh.1.2,hh.2⟩
  let a (i j : Fin m) := digit (2^b) (y i).bits j.val
  have hc (i j : Fin m) : a i j % p = if i = j then 1 else 0 := by
    obtain ⟨q,hq,hf⟩ := (ht i).2
    unfold a
    rw [hq,mod_of_mask hp hm hf _ _ j.isLt]
    simp only [Fin.val_inj]
  have hv (i : Fin m) : (∑ j : Fin m, (a i j : ℝ) * z j.val) = 0 := by
    have he : Spells (2^b) z (y i) 0 := mix_sound h _ _
    exact (expand he (by omega) (ht i).1 hz).symm
  intro i hi
  exact congrFun (lift hp a hc (fun j => z j.val) hv) ⟨i,hi⟩

def run (b p M : ℕ) (x : Positions h k) (rows : List (List (Fin h))) (cert : List ℕ) : Bool :=
  checked b p M (h+(h+1)*k) (rows.map (row (2^b) x)) cert

theorem independent {x : Positions h k} {rows : List (List (Fin h))} {cert : List ℕ}
    (hn : ∀ s ∈ rows, s.Nodup) (hp : run b p M x rows cert = true) :
    Independent x rows := by
  intro y t v hz
  unfold run at hp
  have hv := sound (z:=vector y t v) (by
    intro w hw
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hw
    rw [←hz s hs]
    exact row_spells _ _ _ _ (hn s hs)) (by
      intro l hl
      have he : ¬ (l-h)/(h+1) < k := by
        rw [Nat.div_lt_iff_lt_mul (by omega),mul_comm]
        omega
      simp [vector,he,show ¬ l < h by omega]) hp
  have lt (i : Fin k) : start h i + (h+1) ≤ h+(h+1)*k := by
    have hi := Nat.mul_le_mul_left (h+1) i.isLt
    rw [Nat.mul_succ] at hi
    unfold start
    omega
  refine ⟨funext (fun j => ?_),funext (fun i => ?_),funext (fun i => funext (fun j => ?_))⟩
  · simpa only [Pi.zero_apply,vec_first] using hv j.val (by omega)
  · simpa only [Pi.zero_apply,vec_base] using hv (start h i) (by have := lt i;omega)
  · simpa only [Pi.zero_apply,vec_move] using hv (start h i + (j.val+1)) (by have := lt i;omega)

theorem ranked {d : ℕ} {dims : Fin d → ℕ} {x : Positions h k} {π : Fin h → Fin d}
    {rows : List (List (Fin h))} {cert : List ℕ}
    (h₁ : valid dims π x rows = true) (h₂ : run b p M x rows cert = true) : Ranked dims k := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    List.mem_finRange,forall_const] at h₁
  obtain ⟨⟨⟨hp,hb⟩,hx⟩,hr⟩ := h₁
  exact ⟨_,π,x,rows,hp,hb,hx,hr,independent
    (fun _ h => List.Nodup.of_map _ (hr _ h).2) h₂⟩

end RankCompetition.TR05.Radix.Residue
