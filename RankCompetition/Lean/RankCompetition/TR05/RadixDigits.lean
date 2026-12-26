module

public import RankCompetition.TR05.Ranked
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
Lifting a packed certificate to the real differential. Only the
matrix of integer row combinations is reduced modulo p. Its determinant
is certified nonzero by the identity over ZMod p.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.TR05.Radix.Residue

variable {m B p : ℕ}

def digit (B w : ℕ) : ℕ → ℕ
  | 0 => w % B
  | j+1 => digit B (w/B) j

theorem expand {z : ℕ → ℝ} {w : Word} {x : ℝ}
    (hw : Spells B z w x) (hb : 1 < B) (hs : w.size < B)
    (hz : ∀ j, m ≤ j → z j = 0) :
    x = ∑ j : Fin m, (digit B w.bits j.val : ℝ) * z j.val := by
  induction m generalizing w x z with
  | zero =>
    obtain ⟨l,_,_,rfl⟩ := hw
    have he : z = 0 := funext fun j => hz j (Nat.zero_le _)
    rw [he,sum_list_map_count]
    simp
  | succ m ih =>
    obtain ⟨l,hl,he,rfl⟩ := hw
    have hc := lt_of_le_of_lt (List.count_le_length (a:=0) (l:=l)) (hl.symm ▸ hs)
    rw [split_bits] at he
    have h0 : w.bits % B = l.count 0 := by
      rw [← he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
    have h1 : (w.bits/B) = ((dropDigit l).map (B ^ ·)).sum := by
      rw [← he,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hc,zero_add]
    let t : Word := ⟨w.bits / B, (dropDigit l).length⟩
    have ht : Spells B (fun i => z (i+1)) t ((dropDigit l).map (fun i => z (i+1))).sum :=
      ⟨dropDigit l,rfl,h1.symm,rfl⟩
    have he' := ih ht (lt_of_le_of_lt (digit_le l) (hl.symm ▸ hs))
      (fun i hi => hz (i+1) (by omega))
    rw [split_eval,Fin.sum_univ_succ,he']
    simp only [Fin.val_zero,digit,h0,Fin.val_succ,t]

theorem lift (hp : 1 < p) (a : Fin m → Fin m → ℕ)
    (hc : ∀ i j, a i j % p = if i = j then 1 else 0)
    (v : Fin m → ℝ) (hv : ∀ i, (∑ j, (a i j : ℝ) * v j) = 0) : v = 0 := by
  have : Fact (1 < p) := ⟨hp⟩
  let L : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => a i j
  let f := Int.castRingHom (ZMod p)
  have hmod : f.mapMatrix L = 1 := by
    ext i j
    change ((↑(a i j) : ℤ) : ZMod p) = _
    rw [Int.cast_natCast,← ZMod.natCast_mod, hc, Matrix.one_apply]
    split <;> simp
  have hdet : L.det ≠ 0 := by
    intro hd
    have hh := f.map_det L
    rw [hd,map_zero,hmod,Matrix.det_one] at hh
    exact zero_ne_one hh
  let g := Int.castRingHom ℝ
  have hu : (g.mapMatrix L).det ≠ 0 := by
    rw [← g.map_det]
    exact Int.cast_ne_zero.mpr hdet
  apply Matrix.eq_zero_of_mulVec_eq_zero hu
  funext i
  simpa [Matrix.mulVec,dotProduct,g,L] using hv i

end RankCompetition.TR05.Radix.Residue
