module

public import RankCompetition.NR01.GalePrune

/-!
A successful check excludes every chain starting at the specified
index. A cache is arbitrary until the separate agreement proof is given.
Branches are checked by ordinary kernel reduction.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

open Bits

structure Engine where
  event : Table
  data : ℕ → ℕ

def Engine.Sound (p : Engine) := ∀ i < 32, p.data i = matrix p.event i

def draw (p : Engine) (s : Node) := Bits.clear 160 1024 (query (p.data s.last) s)

def tree (p : Engine) : ℕ → Node → Bool
  | 0,_ => false
  | d+1,s =>
    let s := trim p.event s d
    let a := draw p s
    every (fun j => tree p d (advance p.event s a j)) 32 (room s a d)

def beginAt (n i : ℕ) : Node := ⟨i,(1 <<< n) - (2 <<< i),0,0⟩

def NoChain (e : Table) (n : ℕ) :=
  ∀ f, Chain e f → (∀ i < 25, f 0 ≤ f i ∧ f i < n) → False

variable {p : Engine} {s : Node} {i j d n : ℕ}

theorem tree_sound (hp : p.Sound) (h : tree p d s = true)
    {f : ℕ → ℕ} (c : Chain p.event f) (hf : Follows p.event f i s) (hi : d+i = 24) :
    False := by
  induction d generalizing i s with
  | zero => simp [tree] at h
  | succ d ih =>
    have ht := hf.trimmed c (d:=d) (by omega)
    have he : draw p (trim p.event s d) = board p.event (trim p.event s d) := by
      rw [draw,hp _ (by rw [ht.now];exact c.low _ (by omega))];rfl
    simp only [tree,he] at h
    have hs := ht.survives c (by omega)
    rw [show 23-i = d by omega] at hs
    exact ih (every_true h hs) (ht.next c (by omega)) (by omega)

theorem high_bit (h₁ : i < j) (h₂ : j < n) : (beginAt n i).live.testBit j := by
  have he : (beginAt n i).live = (2^(n-(i+1))-1) <<< (i+1) := by
    simp only [beginAt,Nat.shiftLeft_eq,one_mul,Nat.sub_mul]
    rw [← pow_add,Nat.sub_add_cancel (show i+1 ≤ n by omega),pow_succ']
  rw [he,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega

theorem exclude (hp : p.Sound) (ha : ∀ i < n, tree p 24 (beginAt n i) = true) :
    NoChain p.event n := by
  intro f c h
  refine tree_sound hp (ha _ (h 0 (by decide)).2) c (i:=0)
    ⟨rfl,?_,?_,?_⟩ rfl
  · intro j hj hj'
    exact high_bit (lt_of_le_of_ne (h j hj').1
      (fun he => hj.ne (c.distinct (mem_range.mpr (by decide)) (mem_range.mpr hj') he)))
      (h j hj').2
  · simp [beginAt]
  simp [beginAt]

end RankCompetition.NR01.Gale
