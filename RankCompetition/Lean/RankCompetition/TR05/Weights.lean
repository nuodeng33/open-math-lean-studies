module

public import RankCompetition.TR05.Radix

/-!
A certificate consists of the signed multipliers of the given rows, one
list per coordinate. If all the rows annihilate a real vector, the checks
below force each of its first coordinates to vanish.
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.TR05.Radix

variable {B : ℕ} {z : ℕ → ℝ}

def total {ι : Type} (f : ι → Word) (s : List ι) : Word :=
  s.foldr (fun i w => plus (f i) w) zero

theorem spells_total {ι : Type} {f : ι → Word} {x : ι → ℝ} (s : List ι)
    (h : ∀ i ∈ s, Spells B z (f i) (x i)) : Spells B z (total f s) (s.map x).sum := by
  induction s with
  | nil => exact Spells.nil
  | cons i s ih =>
    exact (h i (List.mem_cons_self ..)).add (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

def combine : List Word → List ℕ → Word
  | w::ws,a::as => plus (scale a w) (combine ws as)
  | _,_ => zero

theorem combine_sound {rows : List Word} (h : ∀ w ∈ rows, Spells B z w 0)
    (weights : List ℕ) : Spells B z (combine rows weights) 0 := by
  induction rows generalizing weights with
  | nil => cases weights <;> exact Spells.nil
  | cons w rows ih =>
    cases weights with
    | nil => exact Spells.nil
    | cons a weights =>
      have he := ((h _ (List.mem_cons_self ..)).mul a).add
        (ih (fun v hv => h _ (List.mem_cons_of_mem w hv)) weights)
      simp only [mul_zero,zero_add] at he
      exact he

structure ProofRow where
  factor : ℕ
  pos : List ℕ
  neg : List ℕ

def check (B : ℕ) (rows : List Word) (j : ℕ) (p : ProofRow) : Bool :=
  let l := combine rows p.pos
  let r := plus (combine rows p.neg) (scale p.factor (atom B j))
  decide (0 < p.factor) && decide (l.size < B) && decide (r.size < B) && (l.bits == r.bits)

theorem check_sound (hB : 1 < B) {rows : List Word}
    (h : ∀ w ∈ rows, Spells B z w 0)
    {j : ℕ} {p : ProofRow} (ok : check B rows j p = true) : z j = 0 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨hf,hl⟩,hr⟩,he⟩ := ok
  have hy := (combine_sound h p.pos).agree
    ((combine_sound h p.neg).add ((Spells.one j).mul p.factor)) hB hl hr he
  rw [zero_add] at hy
  exact (mul_eq_zero.mp hy.symm).resolve_left (Nat.cast_ne_zero.mpr hf.ne')

def verify (B : ℕ) (rows : List Word) (cert : List ProofRow) : Bool :=
  decide (1 < B) && (cert.zipIdx).all (fun p => check B rows p.2 p.1)

theorem sound {rows : List Word} (h : ∀ w ∈ rows, Spells B z w 0)
    {cert : List ProofRow} (ok : verify B rows cert = true) :
    ∀ j < cert.length, z j = 0 := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  intro j hj
  have hm : (cert[j], j) ∈ cert.zipIdx := by
    exact List.mem_iff_getElem.mpr ⟨j,by simpa using hj,by simp⟩
  exact check_sound ok.1 h (ok.2 _ hm)

end RankCompetition.TR05.Radix
