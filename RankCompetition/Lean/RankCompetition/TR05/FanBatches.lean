module

public import RankCompetition.TR05.GroupMinors

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset

namespace RankCompetition.TR05.Fan.Packing

private theorem recover {n x y : ℕ} (hd : x / n = y / n) (hm : x % n = y % n) :
    x = y := by
  rw [← Nat.div_add_mod x n, hd, hm, Nat.div_add_mod]

private def shift {h : ℕ} (i : ℕ) (t : Fin h) : ℕ :=
  if i = 1 then if t.val = 0 then h - 1 else t.val - 1 else t.val

private theorem short {h : ℕ} (i : ℕ) (t : Fin h) : shift i t < h := by
  unfold shift
  split_ifs <;> omega

private theorem inject {h : ℕ} (i : ℕ) : Function.Injective (shift (h := h) i) := by
  intro s t e
  apply Fin.ext
  unfold shift at e
  split_ifs at e <;> omega

private theorem size {r n : ℕ} (s : Finset (Fin r)) (a : s → ℕ)
    (ha : ∀ i, a i < n) (hi : Function.Injective a) : s.card ≤ n := by
  let f : s → Fin n := fun i => ⟨a i, ha i⟩
  have hf : Function.Injective f := fun _ _ e => hi (congrArg Fin.val e)
  simpa using Fintype.card_le_of_injective f hf

theorem batches {r h R c : ℕ} (hr : 2 ≤ r) (hh : 2 ≤ h) (hR : h ≤ R) (hc : h ≤ c)
    (ha : r * h ≤ c * R) :
    ∃ (m : ℕ) (g : Fin r → Fin m) (w : Fin m → ℕ) (f : Fin r → Fin h → Fin R),
      (∑ j, w j) = c ∧ g ⟨0, by omega⟩ = g ⟨1, by omega⟩ ∧
      (∀ i, Function.Injective (f i)) ∧
      (∀ t : Fin h, t.val ≠ 0 → f ⟨0, by omega⟩ t = f ⟨1, by omega⟩ t) ∧
      (∀ j, (univ.filter (fun i => g i = j)).card ≤ R) ∧
      ∀ j b, (univ.filter (fun i => g i = j ∧ b ∈ Set.range (f i))).card ≤ w j := by
  have hp : 0 < h := by omega
  have rp : 0 < R := by omega
  have pos : 0 < c / h := Nat.div_pos hc hp
  have cap (i : Fin r) : i.val / R * h * R + (i.val % R + 1) * h ≤ c * R := by
    calc
      _ = (R * (i.val / R) + i.val % R + 1) * h := by ring
      _ ≤ c * R := by
        rw [Nat.div_add_mod]
        exact (Nat.mul_le_mul_right h i.isLt).trans ha
  have fit (i : Fin r) : i.val / R ≤ c / h :=
    (Nat.le_div_iff_mul_le hp).mpr ((Nat.mul_le_mul_right_iff rp).mp
      ((Nat.le_add_right _ _).trans (cap i)))
  let g (i : Fin r) : Fin (c / h + 1) := ⟨i.val / R, Nat.lt_succ_of_le (fit i)⟩
  let w (j : Fin (c / h + 1)) := if j.val < c / h then h else c % h
  let base (i : Fin r) := if (g i).val < c / h then i.val % R else i.val % R * h
  let f (i : Fin r) (t : Fin h) : Fin R :=
    ⟨(base i + shift i.val t) % R, Nat.mod_lt _ rp⟩
  have d : 1 / R = 0 := Nat.div_eq_of_lt (by omega)
  refine ⟨_, g, w, f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_castSucc]
    simp [w, mul_comm (c / h) h, Nat.div_add_mod]
  · apply Fin.ext
    simp [g, d]
  · intro i s t e
    have he : base i + shift i.val s ≡ base i + shift i.val t [MOD R] :=
      congrArg Fin.val e
    exact inject i.val ((Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) he).eq_of_lt_of_lt
      ((short _ _).trans_le hR) ((short _ _).trans_le hR))
  · intro t ht
    apply Fin.ext
    have e : 1 % R = 1 := Nat.mod_eq_of_lt (by omega)
    have u : 1 + (t.val - 1) = t.val := by omega
    simp [f, base, g, shift, d, pos, e, ht, u]
  · intro j
    refine size _ (fun i => i.val.val % R) (fun _ => Nat.mod_lt _ rp) ?_
    intro i k e
    exact Subtype.ext (Fin.ext (recover (congrArg Fin.val
      (((mem_filter.mp i.property).2).trans (mem_filter.mp k.property).2.symm)) e))
  intro j b
  let s := univ.filter (fun i => g i = j ∧ b ∈ Set.range (f i))
  have group (i : s) : g i.val = j := (mem_filter.mp i.property).2.1
  have hit (i : s) : ∃ t, f i.val t = b := (mem_filter.mp i.property).2.2
  choose t ht using hit
  let a (i : s) := shift i.val.val (t i)
  have small (i : s) : a i < h := short _ _
  have same (i k : s) (e : i.val.val % R = k.val.val % R) : i = k :=
    Subtype.ext (Fin.ext (recover (congrArg Fin.val ((group i).trans (group k).symm)) e))
  have color (i : s) : (base i.val + a i) % R = b.val := congrArg Fin.val (ht i)
  unfold w
  split
  · rename_i hj
    refine size s a small ?_
    intro i k e
    have he := (color i).trans (color k).symm
    simp only [base, group, ite_eq_left hj, e] at he
    exact same i k ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) he).eq_of_lt_of_lt
      (Nat.mod_lt _ rp) (Nat.mod_lt _ rp))
  · rename_i hj
    let x (i : s) := i.val.val % R * h + a i
    have eq (i : s) : x i % R = b.val := by
      simpa only [base, group, ite_eq_right hj, x] using color i
    refine size s (fun i => x i / R) ?_ ?_
    · intro i
      have q : i.val.val / R = c / h := by
        change (g i.val).val = _
        rw [group]
        omega
      have u := cap i.val
      rw [q, Nat.add_mul (i.val.val % R), one_mul] at u
      have v : c / h * h * R + c % h * R = c * R := by
        rw [← Nat.add_mul, mul_comm (c / h), Nat.div_add_mod]
      apply (Nat.div_lt_iff_lt_mul rp).mpr
      unfold x
      have := small i
      omega
    · intro i k e
      have div (l : s) : x l / h = l.val.val % R := by
        unfold x
        rw [mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt (small l), add_zero]
      apply same
      rw [← div i, ← div k, recover e ((eq i).trans (eq k).symm)]

end RankCompetition.TR05.Fan.Packing
