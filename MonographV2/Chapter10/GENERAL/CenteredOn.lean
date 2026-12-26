import RecoveredTables
import CenteredSmooth
namespace MF01.General
open Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
noncomputable section
variable {P₀ : Type*} [TopologicalSpace P₀]
variable {U : Set P₀}
open Set

def CoeffOn (U : Set P₀) (f:P₀→P) : Prop := ∀ n, ContinuousOn (fun p => (f p).coeff n) U

theorem coeffOn_const (c:P) : CoeffOn U (fun _ : P₀ => c) := fun _ => continuousOn_const

theorem coeffOn_add {f g:P₀→P} (hf:CoeffOn U f) (hg:CoeffOn U g) :
    CoeffOn U (fun p => f p+g p) := by
  intro n
  simp only [coeff_add]
  exact (hf n).add (hg n)

theorem coeffOn_sub {f g:P₀→P} (hf:CoeffOn U f) (hg:CoeffOn U g) :
    CoeffOn U (fun p => f p-g p) := by
  intro n
  simp only [coeff_sub]
  exact (hf n).sub (hg n)

theorem coeffOn_mul {f g:P₀→P} (hf:CoeffOn U f) (hg:CoeffOn U g) :
    CoeffOn U (fun p => f p*g p) := by
  intro n
  simp only [coeff_mul]
  apply continuousOn_finsetSum
  intro ij _
  exact (hf ij.1).mul (hg ij.2)

theorem coeffOn_pow {f:P₀→P} (hf:CoeffOn U f) (k:ℕ) :
    CoeffOn U (fun p => f p^k) := by
  induction k with
  | zero => simpa using coeffOn_const (P₀:=P₀) 1
  | succ k hk => simpa only [pow_succ] using coeffOn_mul hk hf

theorem coeffOn_C {f:P₀→ℝ} (hf:ContinuousOn f U) : CoeffOn U (fun p => C (f p)) := by
  intro n
  by_cases hn:n=0
  · subst n
    simpa using hf
  · simp [coeff_C,hn]
    exact continuousOn_const

theorem coeffOn_sum {ι : Type*} (s:Finset ι) {f:ι→P₀→P}
    (hf:∀ i∈s,CoeffOn U (f i)) : CoeffOn U (fun p => ∑ i∈s,f i p) := by
  intro n
  simp only [finsetSum_coeff]
  apply continuousOn_finsetSum
  intro i hi
  exact hf i hi n

theorem canonicalFlag_on (u d : P₀→ℕ→ℕ→ℝ)
    (hu:∀ j i,ContinuousOn (fun p => u p j i) U)
    (hd:∀ j i,ContinuousOn (fun p => d p j i) U) (j:ℕ) :
    CoeffOn U (fun p=>canonicalFlag (u p) (d p) j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _|_|_|j
    · simpa only [canonicalFlag] using coeffOn_const (P₀:=P₀) X
    · simpa only [Nat.zero_add,canonicalFlag] using coeffOn_const (P₀:=P₀) (X^2)
    · simpa only [Nat.zero_add,Nat.reduceAdd,canonicalFlag] using coeffOn_const (P₀:=P₀) (X^4)
    · let V := fun p => canonicalFlag (u p) (d p) (j+2)
      let U₁ := fun p => ∑ i : Fin (j+2), C (u p (j+3) i)*canonicalFlag (u p) (d p) i
      let D := fun p => ∑ i : Fin (j+2), C (d p (j+3) i)*canonicalFlag (u p) (d p) i
      let W := fun p => (V p+U₁ p)^2-D p^2
      have hV : CoeffOn U V := ih (j+2) (by omega)
      have hU : CoeffOn U U₁ := coeffOn_sum _ (fun i _ => coeffOn_mul (coeffOn_C (hu _ _)) (ih i (by have := i.isLt; omega)))
      have hD : CoeffOn U D := coeffOn_sum _ (fun i _ => coeffOn_mul (coeffOn_C (hd _ _)) (ih i (by have := i.isLt; omega)))
      have hW : CoeffOn U W := coeffOn_sub (coeffOn_pow (coeffOn_add hV hU) 2) (coeffOn_pow hD 2)
      simp only [canonicalFlag]
      change CoeffOn U (fun p => W p - C ((W p).coeff 0) - ∑ i:Fin (j+3),C ((W p).coeff (2^i.val))*canonicalFlag (u p) (d p) i)
      exact coeffOn_sub (coeffOn_sub hW (coeffOn_C (hW 0)))
        (coeffOn_sum _ (fun i _ => coeffOn_mul (coeffOn_C (hW _)) (ih i (by have := i.isLt; omega))))

theorem decodeRow_on (B:P₀→ℕ→Poly) (W:P₀→Poly)
    (hB:∀ j,CoeffOn U (fun p=>B p j)) (hW:CoeffOn U W) (n i:ℕ) :
    ContinuousOn (fun p=>decodeRow (B p) n (W p) i) U := by
  induction n generalizing W with
  | zero =>
    simp only [decodeRow]
    split
    · exact hW 0
    · exact continuousOn_const
  | succ n ih =>
    simp only [decodeRow]
    split
    · exact hW (2^n)
    · exact ih _ (coeffOn_sub hW (coeffOn_mul (coeffOn_C (hW (2^n))) (hB n)))

structure CenteredOn (U:Set P₀) (F:P₀→CenteredData) : Prop where
  ha : ContinuousOn (fun x=>(F x).a) U
  hb : ContinuousOn (fun x=>(F x).b) U
  hlam : ContinuousOn (fun x=>(F x).lambda) U
  hc : ∀ r,ContinuousOn (fun x=>(F x).c r) U
  hu : ∀ j i,ContinuousOn (fun x=>(F x).u j i) U
  hd : ∀ j i,ContinuousOn (fun x=>(F x).d j i) U
  hr : ∀ r,ContinuousOn (fun x=>(F x).read r) U
  hp : ∀ r i,ContinuousOn (fun x=>(F x).pad r i) U

lemma CenteredOn.N {F:P₀→CenteredData} (h:CenteredOn U F) (j:ℕ) :
    CoeffOn U (fun x=>(F x).N j) := canonicalFlag_on (fun x=>(F x).u) (fun x=>(F x).d) h.hu h.hd j

lemma CenteredOn.mean {F:P₀→CenteredData} (h:CenteredOn U F) (j:ℕ) :
    CoeffOn U (fun x=>(F x).U j) := by
  simp only [CenteredData.U]
  split
  · exact coeffOn_const 0
  · exact coeffOn_sum _ (fun i _=>coeffOn_mul (coeffOn_C (h.hu _ _)) (h.N i))

lemma CenteredOn.D {F:P₀→CenteredData} (h:CenteredOn U F) (j:ℕ) :
    CoeffOn U (fun x=>(F x).D j) := by
  simp only [CenteredData.D]
  split
  · exact coeffOn_const 0
  · split
    · exact coeffOn_mul (coeffOn_C h.hb) (coeffOn_const X)
    · exact coeffOn_sum _ (fun i _=>coeffOn_mul (coeffOn_C (h.hd _ _)) (h.N i))

lemma CenteredOn.operand {F:P₀→CenteredData} (h:CenteredOn U F) (j b:ℕ) :
    CoeffOn U (fun x=>(F x).operand j b) := by
  unfold CenteredData.operand
  apply coeffOn_add _ (coeffOn_C (h.hc _))
  apply coeffOn_add (coeffOn_add (h.N j) (h.mean j))
  split
  · exact h.D j
  · intro n
    simp only [coeff_neg]
    exact (h.D j n).neg

lemma CenteredOn.register {F:P₀→CenteredData} (h:CenteredOn U F) (j:ℕ) :
    CoeffOn U (fun x=>(F x).register j) := by
  cases j with
  | zero => exact coeffOn_add (coeffOn_const X) (coeffOn_C h.ha.neg)
  | succ j => exact coeffOn_mul (h.operand j 0) (h.operand j 1)

lemma CenteredOn.output {F:P₀→CenteredData} (h:CenteredOn U F) (m:ℕ) :
    CoeffOn U (fun x=>(F x).output m) :=
  coeffOn_add (coeffOn_add (coeffOn_mul (coeffOn_C h.hlam) (h.N m))
    (coeffOn_C (h.hr 0))) (coeffOn_sum _ (fun i _=>coeffOn_mul (coeffOn_C (h.hr _)) (h.N i)))

lemma CenteredOn.rows {F:P₀→CenteredData} (h:CenteredOn U F) (m r i:ℕ) :
    ContinuousOn (fun x=>(F x).rows m r i) U := by
  unfold CenteredData.rows
  split
  · split
    · exact decodeRow_on _ _ h.register (h.operand _ _) _ _
    · exact h.hp r i
  · split
    · exact decodeRow_on _ _ h.register (h.output _) _ _
    · exact h.hp r i

theorem CenteredOn.compile {F:P₀→CenteredData} (h:CenteredOn U F) (m:ℕ) :
    ContinuousOn (fun x=>(F x).compile m) U := by
  apply continuousOn_pi.mpr
  intro i
  exact h.rows m (i.val/(m+2)) (i.val%(m+2))


#print axioms CenteredOn.compile
end
end MF01.General
