import BReflection.TransferBase64Soundness

/-! A rational sparse evaluator over arbitrary commutative rational algebras.
No field cancellation is used in the target, allowing square-zero directions. -/
namespace MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.TransferBase64

abbrev RP := List (ℕ × ℚ)

def digit64 : ℕ → ℕ → ℕ
  | m, 0 => m % 64
  | m, j+1 => digit64 (m/64) j

theorem evalMKey_zero_high {A : Type*} [CommRing A] (x : ℕ → A) (cut : ℕ) :
    ∀ (n i j k : ℕ), j < n → cut < digit64 k j → (x (i+j))^(cut+1) = 0 →
      evalMKey x n i k = 0
  | 0, _, _, _, h, _, _ => by omega
  | n+1, i, 0, k, _, h, hz => by
    simp only [digit64] at h
    rw [Nat.add_zero] at hz
    rw [evalMKey, show k%64 = cut+1 + (k%64-(cut+1)) by omega, pow_add, hz, zero_mul, zero_mul]
  | n+1, i, j+1, k, hj, h, hz => by
    rw [evalMKey, evalMKey_zero_high x cut n (i+1) j (k/64) (by omega) h
      (by simpa only [show i+1+j=i+(j+1) by omega] using hz), mul_zero]

def expsLeR (n d : ℕ) : RP → Bool
  | [] => true
  | (m,_)::xs => mkeyExpsLe n d m && expsLeR n d xs

def mergeAux : ℕ → RP → RP → RP
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | t+1, (m,c)::xs, (n,d)::ys =>
    if Nat.blt m n then (m,c)::mergeAux t xs ((n,d)::ys)
    else if Nat.blt n m then (n,d)::mergeAux t ((m,c)::xs) ys
    else if c+d=0 then mergeAux t xs ys
    else (m,c+d)::mergeAux t xs ys

def mergeRat (p q : RP) : RP := mergeAux (p.length + q.length) p q

def scaleRat (c : ℚ) : RP → RP
  | [] => []
  | (m,d)::xs => if c*d=0 then scaleRat c xs else (m,c*d)::scaleRat c xs

def negRat : RP → RP
  | [] => []
  | (m,c)::xs => (m,-c)::negRat xs

def mulTermRat (m : ℕ) (c : ℚ) : RP → RP
  | [] => []
  | (k,d)::xs => (m+k,c*d)::mulTermRat m c xs

def mulRat : RP → RP → RP
  | [], _ => []
  | (m,c)::xs, ys => mergeRat (mulTermRat m c ys) (mulRat xs ys)

variable {A : Type*} [CommRing A] [Algebra ℚ A]

def evalR (n : ℕ) (x : ℕ → A) : RP → A
  | [] => 0
  | (m,c)::p => algebraMap ℚ A c * evalMKey x n 0 m + evalR n x p

theorem evalR_append (n : ℕ) (x : ℕ → A) : ∀ p q : RP,
    evalR n x (p ++ q) = evalR n x p + evalR n x q
  | [], q => by simp [evalR]
  | (m,c)::p, q => by simp only [List.cons_append, evalR, evalR_append n x p q, add_assoc]

theorem evalR_mergeAux (n : ℕ) (x : ℕ → A) :
    ∀ t (p q : RP), evalR n x (mergeAux t p q) = evalR n x p + evalR n x q
  | 0, p, q => evalR_append n x p q
  | _+1, [], q => by simp [mergeAux, evalR]
  | _+1, (m,c)::p, [] => by simp [mergeAux, evalR]
  | t+1, (m,c)::p, (k,d)::q => by
    dsimp only [mergeAux]
    by_cases h : Nat.blt m k = true
    · simp only [h, ↓reduceIte, evalR, evalR_mergeAux n x t p ((k,d)::q)]
      ring
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      by_cases h' : Nat.blt k m = true
      · simp only [h', ↓reduceIte, evalR, evalR_mergeAux n x t ((m,c)::p) q]
        ring
      · simp only [h', Bool.false_eq_true, ↓reduceIte]
        have hk : k = m := by
          rw [Nat.blt_eq] at h h'
          omega
        subst k
        by_cases he : c+d = 0
        · simp only [he, ↓reduceIte, evalR_mergeAux n x t p q, evalR]
          have : algebraMap ℚ A d = -algebraMap ℚ A c := by
            rw [show d = -c from eq_neg_of_add_eq_zero_left ((add_comm d c).trans he), map_neg]
          rw [this]
          ring
        · simp only [he, ↓reduceIte, evalR, evalR_mergeAux n x t p q, map_add]
          ring

theorem evalR_merge (n : ℕ) (x : ℕ → A) (p q : RP) :
    evalR n x (mergeRat p q) = evalR n x p + evalR n x q := evalR_mergeAux n x _ _ _

theorem evalR_neg (n : ℕ) (x : ℕ → A) : ∀ p : RP, evalR n x (negRat p) = -evalR n x p
  | [] => by simp [negRat,evalR]
  | (m,c)::p => by
    simp only [negRat,evalR,evalR_neg n x p,map_neg]
    ring

theorem evalR_scale (n : ℕ) (x : ℕ → A) (c : ℚ) : ∀ p : RP,
    evalR n x (scaleRat c p) = algebraMap ℚ A c * evalR n x p
  | [] => by simp [scaleRat,evalR]
  | (m,d)::p => by
    rw [scaleRat]
    split
    · rename_i he
      rw [evalR_scale n x c p, evalR, mul_add, ← mul_assoc, ← map_mul, he, map_zero,
        zero_mul, zero_add]
    · rw [evalR, evalR_scale n x c p, evalR, map_mul]
      ring

theorem evalR_mulTerm (n : ℕ) (x : ℕ → A) {d1 d2 : ℕ} (hd : d1+d2 ≤ 63)
    {m : ℕ} (hm : mkeyExpsLe n d1 m = true) (c : ℚ) :
    ∀ q, expsLeR n d2 q = true → evalR n x (mulTermRat m c q) =
      algebraMap ℚ A c * evalMKey x n 0 m * evalR n x q
  | [], _ => by simp [evalR,mulTermRat]
  | (k,d)::q, h => by
    simp only [expsLeR,Bool.and_eq_true] at h
    rw [mulTermRat,evalR,evalR_mulTerm n x hd hm c q h.2,
      evalMKey_add_of_le x hd n 0 _ _ hm h.1, evalR, map_mul]
    ring

theorem evalR_mul (n : ℕ) (x : ℕ → A) {d1 d2 : ℕ} (hd : d1+d2 ≤ 63) :
    ∀ p q, expsLeR n d1 p = true → expsLeR n d2 q = true →
      evalR n x (mulRat p q) = evalR n x p * evalR n x q
  | [], _, _, _ => by simp [mulRat,evalR]
  | (m,c)::p, q, hp, hq => by
    simp only [expsLeR,Bool.and_eq_true] at hp
    rw [mulRat, evalR_merge, evalR_mulTerm n x hd hp.1 c q hq,
      evalR_mul n x hd p q hp.2 hq, evalR, add_mul]

#print axioms evalMKey_zero_high
#print axioms evalR_merge
#print axioms evalR_neg
#print axioms evalR_scale
#print axioms evalR_mul
end MF25.ReflectionSixthPacket.RatJet
