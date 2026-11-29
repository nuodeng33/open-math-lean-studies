import MatrixCertificates.MultiplicationOcticSection
import MatrixCertificates.MultiplicationRank32Coefficients

/-! Exact linear algebra used in the seven-coordinate inverse of the centered
product20 chart. Polynomial coefficients remain real throughout. -/
namespace MultiplicationBudget.Degree32BLinear
open Polynomial Normal
noncomputable section

/-- Equi-degree leading coefficients must already have been normalized to one.
The input order is highest pivot degree first. -/
def peel : List ℝ[X] → ℝ[X] → List ℝ × ℝ[X]
  | [], p => ([], p)
  | f :: tail, p =>
    let a := p.coeff f.natDegree
    let rest := peel tail (p - a • f)
    (a :: rest.1, rest.2)

theorem peel_identity (fs : List ℝ[X]) (p : ℝ[X]) :
    p = linearPart fs (peel fs p).1 + (peel fs p).2 := by
  induction fs generalizing p with
  | nil => simp [peel, linearPart]
  | cons f fs ih =>
    simp only [peel, linearPart]
    rw [add_assoc, ← ih]; abel

/-- Sufficient echelon conditions, including the empty basis. -/
def Echelon : List ℝ[X] → Prop
  | [] => True
  | f :: tail => f.Monic ∧ (∀ g ∈ tail, g.natDegree < f.natDegree) ∧ Echelon tail

private theorem linearPart_high (fs : List ℝ[X]) (cs : List ℝ) (j : ℕ)
    (h : ∀ f ∈ fs, f.natDegree < j) : (linearPart fs cs).coeff j = 0 := by
  induction fs generalizing cs with
  | nil => cases cs <;> simp [linearPart]
  | cons f fs ih =>
    cases cs with
    | nil => simp [linearPart]
    | cons c cs =>
      simp [linearPart, coeff_eq_zero_of_natDegree_lt (h f (by simp)),
        ih cs (fun g hg => h g (by simp [hg]))]

theorem peel_of_linearPart (fs : List ℝ[X]) (cs : List ℝ) (h : Echelon fs)
    (hl : cs.length = fs.length) :
    peel fs (linearPart fs cs) = (cs, 0) := by
  induction fs generalizing cs with
  | nil =>
    obtain rfl : cs = [] := List.length_eq_zero_iff.mp hl
    simp [peel, linearPart]
  | cons f fs ih =>
    rcases h with ⟨monic, high, tail⟩
    cases cs with
    | nil => simp at hl
    | cons a cs =>
      have hc : (a • f + linearPart fs cs).coeff f.natDegree = a := by
        simp [linearPart_high fs cs _ high, coeff_natDegree, monic.leadingCoeff, smul_eq_mul]
      simp only [linearPart, peel, hc, add_sub_cancel_left]
      rw [ih cs tail (by simpa using hl)]

theorem peel_length (fs : List ℝ[X]) (p : ℝ[X]) : (peel fs p).1.length = fs.length := by
  induction fs generalizing p with
  | nil => rfl
  | cons f fs ih => simp [peel,ih]

/-- Exact membership via a zero remainder, with unique recovered weights. -/
theorem peel_zero_iff (fs : List ℝ[X]) (p : ℝ[X]) (h : Echelon fs) :
    (peel fs p).2 = 0 ↔ ∃ w : List ℝ, w.length = fs.length ∧ p = linearPart fs w := by
  constructor
  · intro hr
    exact ⟨_,peel_length fs p,by simpa [hr] using peel_identity fs p⟩
  · rintro ⟨w,hw,rfl⟩
    rw [peel_of_linearPart fs w h hw]

/-- These are the actual fourteen pivots of W + D·(W + C·W), in descending
order. Distinct pivot degrees are 28,24,22,21,20,16,14,13,12,8,4,2,1,0. -/
def bBasis (c d : ℝ[X]) : List ℝ[X] :=
  [d*(c*c), d*(c*X^4), d*(c*X^2), d*(c*X), d*c, d*X^4, d*X^2, d*X, d,
    c, X^4, X^2, Polynomial.X, 1]

theorem bBasis_echelon (c d : ℝ[X]) (hc : c.Monic) (hd : d.Monic)
    (dc : c.natDegree = 8) (dd : d.natDegree = 12) : Echelon (bBasis c d) := by
  have dx : (Polynomial.X : ℝ[X]).Monic := monic_X
  norm_num [bBasis,Echelon,List.forall_mem_cons, Monic.mul, hc,hd,dx,
    Monic.pow, natDegree_mul, natDegree_pow,hc.ne_zero,hd.ne_zero,dc,dd,and_imp,
    forall_and, or_imp, forall_eq_or_imp]

theorem bModel_iff (p c d : ℝ[X]) (hc : c.Monic) (hd : d.Monic)
    (dc : c.natDegree = 8) (dd : d.natDegree = 12) :
    (peel (bBasis c d) (p-c*d^2)).2 = 0 ↔
      ∃ w : List ℝ, w.length = 14 ∧ p = c*d^2 + linearPart (bBasis c d) w := by
  rw [peel_zero_iff _ _ (bBasis_echelon c d hc hd dc dd)]
  constructor <;> rintro ⟨w,hw,e⟩ <;> refine ⟨w,hw,?_⟩ <;> linear_combination e

/-- The last two products realize the B output whenever C,D and all readout
terms are available in their indicated prefix spaces. -/
theorem two_products {V : Space ℝ} {c d u v r : ℝ[X]}
    (hc : c ∈ V) (hd : d ∈ V) (hu : u ∈ V) (hv : v ∈ V) (hr : r ∈ V) :
    Computes V 2 (c*d^2 + d*(c*u+v) + r) := by
  let g₁ : ℝ[X] := c*(d+u)
  let W := V ⊔ Submodule.span ℝ {g₁}
  have first : g₁ ∈ W := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  let g₂ : ℝ[X] := d*(g₁+v)
  let Z := W ⊔ Submodule.span ℝ {g₂}
  have second : g₂ ∈ Z := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have out : g₂ + r ∈ Z :=
    Z.add_mem second (Submodule.mem_sup_left (Submodule.mem_sup_left hr))
  have eq : c*d^2 + d*(c*u+v) + r = g₂ + r := by dsimp [g₁,g₂]; ring
  rw [eq]
  exact .gate hc (V.add_mem hd hu) (.gate (Submodule.mem_sup_left hd)
    (W.add_mem first (Submodule.mem_sup_left hv)) (.finish out))

/-- Exact inverse of rows 18, 17 and 15 on the nonzero a, lambda stratum.
The three row values are the shift from the zero choices of b, e2 and e1. -/
theorem affine_rows_iff (a t6 t5 t3 d10 d9 c6 c5 b e2 e1 r18 r17 r15 : ℝ)
    (ha : a ≠ 0) (hl : t3+(d10-2*c6)*t5+(d9-2*c5)*t6 ≠ 0) :
    (r18 = t6*b+a*e2 ∧ r17 = t5*b+a*e1 ∧
      r15 = (t3+d10*t5+d9*t6)*b + 2*a*(c5*e2+c6*e1)) ↔
    (b = (r15-2*c5*r18-2*c6*r17)/(t3+(d10-2*c6)*t5+(d9-2*c5)*t6) ∧
      e2 = (r18-t6*b)/a ∧ e1 = (r17-t5*b)/a) := by
  rw [eq_div_iff hl, eq_div_iff ha, eq_div_iff ha]
  constructor
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨by ring,by ring,by ring⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨by linarith only [h₂],by linarith only [h₃],
      by linear_combination -h₁ - 2*c5*h₂ - 2*c6*h₃⟩

theorem constant_recovery (a delta h r11 : ℝ) (ha : a ≠ 0) (hd : delta ≠ 0) :
    r11 = a*delta*h ↔ h = r11/(a*delta) := by
  rw [eq_div_iff (mul_ne_zero ha hd),mul_comm]; exact eq_comm

theorem c1_recovery (t6 c1 r19 : ℝ) (ht : t6 ≠ 0) :
    r19 = t6*c1 ↔ c1 = r19/t6 := by
  rw [eq_div_iff ht,mul_comm]; exact eq_comm

/-- A centered monic octic modulo span(1,X,X²,X⁴). -/
def oct (u v w : ℝ) : ℝ[X] := X^8 + C u*X^6 + C v*X^5 + C w*X^3

def low (b₀ b₁ b₂ b₄ : ℝ) : ℝ[X] := C b₀+C b₁*X+C b₂*X^2+C b₄*X^4

/-- A monic degree-twelve polynomial satisfying the degree-seven prefix
identity, written in the coordinates of the guarded inverse. -/
def twelve (u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ) : ℝ[X] :=
  X^12 + C (u+s)*X^10 + C (v+t)*X^9 + C d₈*X^8 + C (w+u*t+v*s)*X^7 +
  C d₆*X^6 + C d₅*X^5 + C d₃*X^3 + low d₀ d₁ d₂ d₄

private theorem prefix_expansion (u v w s t A B E L b₀ b₁ b₂ b₄ : ℝ) :
    (oct u v w + C A*X^4+C B*X^2+C E*X)*(X^4+C s*X^2+C t*X) +
      C L*oct u v w + low b₀ b₁ b₂ b₄ =
    twelve u v w s t (A+u*s+L) (v*t+A*s+B+L*u) (w*s+A*t+E+L*v)
      (w*t+B*s+b₄) (B*t+E*s+L*w) (E*t+b₂) b₁ b₀ := by
  simp only [oct,low,twelve,map_add,map_mul]; ring

def prefixDelta (u v w s t : ℝ) : ℝ := w - u*t - v*s + 2*s*t

theorem prefixDelta_eq (u v w s t : ℝ) :
    prefixDelta u v w s t = w + 2*(u+s)*(v+t)-3*u*(v+t)-3*v*(u+s)+4*u*v := by
  unfold prefixDelta; ring

/-- Explicit real 4×8 product for every admissible prefix on Δ ≠ 0. -/
theorem prefix_section (u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ)
    (hΔ : prefixDelta u v w s t ≠ 0) :
    ∃ A B E L b₀ b₁ b₂ b₄ : ℝ,
      twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ =
      (oct u v w + C A*X^4+C B*X^2+C E*X)*(X^4+C s*X^2+C t*X) +
        C L*oct u v w + low b₀ b₁ b₂ b₄ := by
  let A := ((d₆-d₈*u)*t+(d₅-d₈*v)*s-v*t^2+u^2*s*t-w*s^2+u*v*s^2-u*s*w-
            (d₃-d₈*w))/prefixDelta u v w s t
  let L := d₈-A-u*s
  let B := d₆-v*t-A*s-L*u
  let E := d₅-w*s-A*t-L*v
  have he : A*(prefixDelta u v w s t) =
      (d₆-d₈*u)*t+(d₅-d₈*v)*s-v*t^2+u^2*s*t-w*s^2+u*v*s^2-u*s*w-(d₃-d₈*w) :=
    (eq_div_iff hΔ).mp rfl
  refine ⟨A,B,E,L,d₀,d₁,d₂-E*t,d₄-w*t-B*s,?_⟩
  rw [prefix_expansion]
  congr 1 <;> dsimp only [B,E,L] <;> try (solve | ring)
  unfold prefixDelta at he
  linear_combination he

/-- A gate exposes its product and preserves the existing registers. -/
private theorem gateThen {V : Space ℝ} {a b p : ℝ[X]} {n : ℕ}
    (ha : a ∈ V) (hb : b ∈ V)
    (next : ∀ W : Space ℝ, V ≤ W → a*b ∈ W → Computes W n p) : Computes V (n+1) p :=
  .gate ha hb (next _ le_sup_left (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))))

private theorem scaled {V : Space ℝ} (k : ℝ) {p : ℝ[X]} (hp : p ∈ V) : C k*p ∈ V := by
  simpa only [← smul_eq_C_mul] using V.smul_mem k hp

private theorem scalarMem {V : Space ℝ} (k : ℝ) (h : (1 : ℝ[X]) ∈ V) : C k ∈ V := by
  simpa using scaled k h

private theorem lowMem {V : Space ℝ} (h₀ : (1 : ℝ[X]) ∈ V) (h₁ : X ∈ V)
    (h₂ : X^2 ∈ V) (h₄ : X^4 ∈ V) (b₀ b₁ b₂ b₄ : ℝ) : low b₀ b₁ b₂ b₄ ∈ V :=
  V.add_mem (V.add_mem (V.add_mem (scalarMem _ h₀) (scaled _ h₁)) (scaled _ h₂)) (scaled _ h₄)

private theorem octic_gate (u v w : ℝ) :
    ∃ a b e d m n : ℝ, (X^4+C a*X+C b*X^2)*(X^4+C e*X+C d*X^2) =
      oct u v w + C m*X^4+C n*X^2 := by
  obtain ⟨a,b,e,d,m,n,h⟩ := Classify32.octic_section 0 u v w
  refine ⟨a,b,e,d,m,n,?_⟩
  simpa [HighStrip.H,HighStrip.G,oct,← pow_mul] using h

/-- Exact four-gate construction from 1 and X, continuing with any real
readout on the resulting registers. -/
theorem withPrefix (u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ)
    (hΔ : prefixDelta u v w s t ≠ 0) {p : ℝ[X]} {n : ℕ}
    (next : ∀ V : Space ℝ, (1 : ℝ[X]) ∈ V → X ∈ V → X^2 ∈ V → X^4 ∈ V →
      oct u v w ∈ V → twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ ∈ V → Computes V n p) :
    Computes (inputs ℝ) (n+4) p := by
  obtain ⟨A,B,E,L,b₀,b₁,b₂,b₄,eq⟩ := prefix_section _ _ _ _ _ _ _ _ _ _ _ _ _ hΔ
  obtain ⟨a,b,e,d,m,k,octeq⟩ := octic_gate u v w
  have h₀ : (1:ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  have h₁ : (X:ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  apply gateThen h₁ h₁
  intro V l h₂
  rw [← sq] at h₂
  apply gateThen h₂ h₂
  intro W j h₄
  rw [← sq,← pow_mul] at h₄
  have hx := j (l h₁)
  have hx₂ := j h₂
  apply gateThen (W.add_mem (W.add_mem h₄ (scaled a hx)) (scaled b hx₂))
    (W.add_mem (W.add_mem h₄ (scaled e hx)) (scaled d hx₂))
  intro S mS ho
  rw [octeq] at ho
  have ho' : oct u v w ∈ S := by
    convert S.sub_mem (S.sub_mem ho (scaled k (mS hx₂))) (scaled m (mS h₄)) using 1; abel
  apply gateThen (S.add_mem (S.add_mem (S.add_mem ho' (scaled A (mS h₄)))
    (scaled B (mS hx₂))) (scaled E (mS hx))) (S.add_mem (S.add_mem (mS h₄)
    (scaled s (mS hx₂))) (scaled t (mS hx)))
  intro Z mz prod
  have H₀ := mz (mS (j (l h₀)))
  have H₁ := mz (mS hx)
  have H₂ := mz (mS hx₂)
  have H₄ := mz (mS h₄)
  apply next Z H₀ H₁ H₂ H₄ (mz ho')
  rw [eq]
  exact Z.add_mem (Z.add_mem prod (scaled L (mz ho'))) (lowMem H₀ H₁ H₂ H₄ ..)

/-- The possible linear corrections after the two final multiplications. -/
private def readoutSpace (V : Space ℝ) (c d : ℝ[X]) : Space ℝ where
  carrier := {p | ∃ u ∈ V, ∃ v ∈ V, ∃ r ∈ V, p = d*(c*u+v)+r}
  zero_mem' := ⟨0,V.zero_mem,0,V.zero_mem,0,V.zero_mem,by ring⟩
  add_mem' := by
    rintro _ _ ⟨u,hu,v,hv,r,hr,rfl⟩ ⟨U,hU,F,hF,R,hR,rfl⟩
    exact ⟨u+U,V.add_mem hu hU,v+F,V.add_mem hv hF,r+R,V.add_mem hr hR,by ring⟩
  smul_mem' := by
    rintro k _ ⟨u,hu,v,hv,r,hr,rfl⟩
    exact ⟨k • u,V.smul_mem k hu,k • v,V.smul_mem k hv,k • r,V.smul_mem k hr,by
      simp only [smul_eq_C_mul]; ring⟩

private theorem linearPart_mem_of {S : Space ℝ} (fs : List ℝ[X]) (w : List ℝ)
    (hs : ∀ f ∈ fs, f ∈ S) : linearPart fs w ∈ S := by
  induction fs generalizing w with
  | nil => cases w <;> exact S.zero_mem
  | cons f fs ih =>
    cases w with
    | nil => exact S.zero_mem
    | cons a w =>
      exact S.add_mem (S.smul_mem _ (hs f (by simp)))
        (ih w (fun g hg => hs g (by simp [hg])))

private theorem bReadout {V : Space ℝ} {c d : ℝ[X]} (h₀ : (1 : ℝ[X]) ∈ V) (h₁ : X ∈ V)
    (h₂ : X^2 ∈ V) (h₄ : X^4 ∈ V) (hc : c ∈ V) (w : List ℝ) :
    linearPart (bBasis c d) w ∈ readoutSpace V c d := by
  have A (f : ℝ[X]) (hf : f ∈ V) : d*(c*f) ∈ readoutSpace V c d :=
    ⟨f,hf,0,V.zero_mem,0,V.zero_mem,by ring⟩
  have B (f : ℝ[X]) (hf : f ∈ V) : d*f ∈ readoutSpace V c d :=
    ⟨0,V.zero_mem,f,hf,0,V.zero_mem,by ring⟩
  have R (f : ℝ[X]) (hf : f ∈ V) : f ∈ readoutSpace V c d :=
    ⟨0,V.zero_mem,0,V.zero_mem,f,hf,by ring⟩
  have D : d ∈ readoutSpace V c d := by simpa using B 1 h₀
  apply linearPart_mem_of
  simp only [bBasis,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨A _ hc,A _ h₄,A _ h₂,A _ h₁,B _ hc,B _ h₄,B _ h₂,B _ h₁,D,
    R _ hc,R _ h₄,R _ h₂,R _ h₁,R _ h₀⟩

/-- With a vanishing fourteen-pivot remainder, the guarded prefix and two
final products give a real program from the original inputs. No assumptions
on the supplied low octic coordinates or on the final readout are needed. -/
theorem computes_of_peel_zero (u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ)
    (hΔ : prefixDelta u v w s t ≠ 0) (p : ℝ[X])
    (c d : ℝ[X]) (hc : c = oct u v w + low b₀ b₁ b₂ b₄)
    (hd : d = twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀)
    (hr : (peel (bBasis c d) (p-c*d^2)).2 = 0) : Computes (inputs ℝ) 6 p := by
  apply withPrefix u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ hΔ (n:=2)
  intro V h₀ h₁ h₂ h₄ ho ht
  have hC : c ∈ V := hc ▸ V.add_mem ho (lowMem h₀ h₁ h₂ h₄ ..)
  have id := peel_identity (bBasis c d) (p-c*d^2)
  rw [hr,add_zero] at id
  obtain ⟨U,hU,F,hF,R,hR,hread⟩ := bReadout h₀ h₁ h₂ h₄ hC (d:=d)
    (peel (bBasis c d) (p-c*d^2)).1
  rw [hread] at id
  have e : p=c*d^2+d*(c*U+F)+R := by linear_combination id
  rw [e]
  exact two_products hC (hd ▸ ht) hU hF hR

private def W5 (c : ℝ[X]) := spanList [c,X^4,X^2,Polynomial.X]

private theorem inW5 (c : ℝ[X]) : (1:ℝ[X]) ∈ W5 c ∧ X ∈ W5 c ∧
    X^2 ∈ W5 c ∧ X^4 ∈ W5 c ∧ c ∈ W5 c := by
  refine ⟨one_mem _,tail_le _ _ (tail_le _ _ (tail_le _ _ (head_mem _ _))),
    tail_le _ _ (tail_le _ _ (head_mem _ _)),tail_le _ _ (head_mem _ _),head_mem _ _⟩

private theorem repr5 {c p : ℝ[X]} (hp : p ∈ W5 c) :
    ∃ a b e f g : ℝ, p = low a b e f + C g*c := by
  obtain ⟨a,cs,hl,h⟩ := repr_linear hp
  change cs.length = 4 at hl
  rcases cs with _ | ⟨g,cs⟩ <;> simp at hl
  rcases cs with _ | ⟨f,cs⟩ <;> simp at hl
  rcases cs with _ | ⟨e,cs⟩ <;> simp at hl
  rcases cs with _ | ⟨b,cs⟩ <;> simp at hl
  subst cs
  refine ⟨a,b,e,f,g,?_⟩
  rw [h]
  simp only [linearPart,low,smul_eq_C_mul]; ring

private theorem fourteen {p c d u v r : ℝ[X]} (hu : u ∈ W5 c) (hv : v ∈ W5 c)
    (hr : r ∈ W5 c) (hp : p = c*d^2+d*(c*u+v)+r) :
    ∃ z : List ℝ, z.length = 14 ∧ p = c*d^2 + linearPart (bBasis c d) z := by
  obtain ⟨u₀,u₁,u₂,u₄,uc,rfl⟩ := repr5 hu
  obtain ⟨v₀,v₁,v₂,v₄,vc,rfl⟩ := repr5 hv
  obtain ⟨r₀,r₁,r₂,r₄,rc,rfl⟩ := repr5 hr
  refine ⟨[uc,u₄,u₂,u₁,u₀+vc,v₄,v₂,v₁,v₀,rc,r₄,r₂,r₁,r₀],rfl,?_⟩
  rw [hp]
  simp only [bBasis,linearPart,low,smul_eq_C_mul,map_add]; ring

private def q4 (z : Fin 35 → ℝ) : ℝ[X] :=
  (X*X+C (z 0)*X)*(X*X+C (z 1)*X)

private def q8 (z : Fin 35 → ℝ) : ℝ[X] :=
  (q4 z+C (z 2)*X+C (z 3)*(X*X))*(q4 z+C (z 4)*X+C (z 5)*(X*X))

private def q12 (z : Fin 35 → ℝ) : ℝ[X] :=
  (q4 z+C (z 6)*X+C (z 7)*(X*X))*(q8 z+C (z 8)*X+C (z 9)*(X*X)+C (z 10)*q4 z)

def wireC (z : Fin 35 → ℝ) : ℝ[X] :=
  q8 z + C (z 11)*X + C (z 12)*(X*X) + C (z 13)*q4 z + C (z 26)

def wireD (z : Fin 35 → ℝ) : ℝ[X] :=
  q12 z + C (z 18)*X + C (z 19)*(X*X) + C (z 20)*q4 z + C (z 21)*q8 z + C (z 33)

private theorem regroup (h d u f v r a k j : ℝ[X]) :
    r + a*d + j*((h-k)*(d+u)) +
      (d+f)*((h-k)*(d+u)+v+k*d) =
    h*(d+f+j)^2+(d+f+j)*(h*(u-f-j)+(v-k*(f+j)-k*(u-f-j)+(a-j*k))) +
      (r-j*v-(a-j*k)*(f+j)) := by ring

local macro "bmem" : tactic => `(tactic| repeat' first | assumption | apply scaled | apply scalarMem | apply Submodule.sub_mem | apply Submodule.add_mem | apply Submodule.neg_mem)

/-- For centered normalized weights, the actual product20 wire admits the
fourteen-pivot representation, with explicitly identified C and D. -/
theorem product20_fourteen (z : Fin 35 → ℝ) (hm : z 34 = 1) (hz : z 0 + z 1 = 0) :
    ∃ w : List ℝ, w.length = 14 ∧
      Rank32.wire .product20 (fun i => C (z i)) X =
        wireC z*(wireD z)^2 + linearPart (bBasis (wireC z) (wireD z)) w := by
  let c := wireC z
  let d := q12 z
  let b := q4 z
  let g := q8 z
  let k := C (z 26)
  let j := C (z 33)
  let a := C (z 32)
  let u := C (z 14)*X+C (z 15)*(X*X)+C (z 16)*b+C (z 17)*g
  let f := C (z 18)*X+C (z 19)*(X*X)+C (z 20)*b+C (z 21)*g
  let v := C (z 22)*X+C (z 23)*(X*X)+C (z 24)*b+C (z 25)*g
  let r := C (z 27)+C (z 28)*X+C (z 29)*(X*X)+C (z 30)*b+C (z 31)*g
  have bc : b = X^4+C (z 0*z 1)*X^2 := by
    dsimp only [b,q4]; rw [map_mul]
    have e : C (z 0)+C (z 1) = (0:ℝ[X]) := by rw [← map_add,hz,map_zero]
    linear_combination X^3*e
  obtain ⟨h₀,h₁,h₂,h₄,hc⟩ := inW5 c
  have hb : b ∈ W5 c := bc ▸ (W5 c).add_mem h₄ (scaled _ h₂)
  have h₂' : (X*X : ℝ[X]) ∈ W5 c := by simpa only [sq] using h₂
  have eg : g = c-C (z 11)*X-C (z 12)*(X*X)-C (z 13)*b-k := by
    dsimp only [c,wireC,g,b,k]; abel
  have hg : g ∈ W5 c := by rw [eg]; dsimp only [k]; bmem
  have eu : u ∈ W5 c := by dsimp only [u]; bmem
  have ef : f ∈ W5 c := by dsimp only [f]; bmem
  have ev : v ∈ W5 c := by dsimp only [v]; bmem
  have er : r ∈ W5 c := by dsimp only [r]; bmem
  have ea : a-j*k = C (z 32-z 33*z 26) := by simp [a,j,k]
  have hD : wireD z = d+f+j := by dsimp only [wireD,d,f,b,g,j]; abel
  have hraw : Rank32.wire .product20 (fun i=>C (z i)) X =
      r+a*d+j*((c-k)*(d+u))+(d+f)*((c-k)*(d+u)+v+k*d) := by
    change r+a*d+j*((g+C (z 11)*X+C (z 12)*(X*X)+C (z 13)*b)*
      (d+C (z 14)*X+C (z 15)*(X*X)+C (z 16)*b+C (z 17)*g))+
      C (z 34)*((d+C (z 18)*X+C (z 19)*(X*X)+C (z 20)*b+C (z 21)*g)*
      ((g+C (z 11)*X+C (z 12)*(X*X)+C (z 13)*b)*
      (d+C (z 14)*X+C (z 15)*(X*X)+C (z 16)*b+C (z 17)*g)+
      C (z 22)*X+C (z 23)*(X*X)+C (z 24)*b+C (z 25)*g+k*d)) = _
    have e : c-k = g+C (z 11)*X+C (z 12)*(X*X)+C (z 13)*b := by
      dsimp only [c,k,g,b,wireC]; abel
    rw [hm,map_one,one_mul,e]
    simp only [u,f,v,add_assoc]
  rw [hD,hraw,regroup]
  apply fourteen (c:=c) (d:=d+f+j) (u:=u-f-j)
    (v:=v-k*(f+j)-k*(u-f-j)+(a-j*k)) (r:=r-j*v-(a-j*k)*(f+j))
  · dsimp only [j]; bmem
  · rw [ea]; dsimp only [k,j]; bmem
  · rw [ea]; dsimp only [k,j]; bmem
  · rfl

private structure Top (p : ℝ[X]) (n : ℕ) (r : ℝ) : Prop where
  monic : p.Monic
  deg : p.natDegree = n
  next : p.nextCoeff = r

private theorem Top.mul {p q : ℝ[X]} {m n : ℕ} {r s : ℝ} (h : Top p m r) (j : Top q n s) :
    Top (p*q) (m+n) (r+s) :=
  ⟨h.monic.mul j.monic,by rw [natDegree_mul h.monic.ne_zero j.monic.ne_zero,h.deg,j.deg],
   by rw [h.monic.nextCoeff_mul j.monic,h.next,j.next]⟩

private theorem Top.small {p q : ℝ[X]} {n : ℕ} {r : ℝ} (h : Top p n r) (s : ℝ)
    (hq : q.natDegree < n-1) : Top (p+C s*q) n r := by
  have low := (natDegree_C_mul_le s q).trans_lt hq
  have lt : (C s*q).natDegree < p.natDegree := by rw [h.deg]; omega
  have d := (natDegree_add_eq_left_of_natDegree_lt lt).trans h.deg
  refine ⟨h.monic.add_of_left (degree_lt_degree lt),d,?_⟩
  have hn : 0 < n := by omega
  rw [nextCoeff_of_natDegree_pos (by omega),d,coeff_add,coeff_eq_zero_of_natDegree_lt low,add_zero]
  simpa only [nextCoeff_of_natDegree_pos (h.deg ▸ hn),h.deg] using h.next

private theorem top_quad (s : ℝ) : Top (X*X+C s*X) 2 s := by
  have l := (natDegree_C_mul_le s (X:ℝ[X])).trans_lt (show (X:ℝ[X]).natDegree<2 by simp)
  have d : ((X:ℝ[X])^2+C s*X).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simpa only [natDegree_X_pow] using l), natDegree_X_pow]
  rw [← sq]
  refine ⟨(monic_X_pow 2).add_of_left (degree_lt_degree (by simpa only [natDegree_X_pow] using l)),d,?_⟩
  rw [nextCoeff_of_natDegree_pos (by omega),d]
  norm_num [coeff_add,coeff_X_pow,coeff_C_mul,coeff_X]

private theorem add_piece {p q : ℝ[X]} {j : ℕ} (h : p.coeff j = 0) (s : ℝ)
    (hq : q.natDegree < j) : (p+C s*q).coeff j = 0 := by
  simp [coeff_add,coeff_C_mul,h,coeff_eq_zero_of_natDegree_lt hq]

private theorem wire_heads (z : Fin 35 → ℝ) :
    let p := Rank32.wire .product20 (fun i=>C (z i)) X
    p.coeff 32 = z 34 ∧ p.coeff 31 = z 34 * (8*(z 0+z 1)) := by
  let a : ℝ[X] := X*X
  let b := q4 z
  let g := q8 z
  let d := q12 z
  let e := (g+C (z 11)*X+C (z 12)*a+C (z 13)*b)*
    (d+C (z 14)*X+C (z 15)*a+C (z 16)*b+C (z 17)*g)
  let f := (d+C (z 18)*X+C (z 19)*a+C (z 20)*b+C (z 21)*g)*
    (e+C (z 22)*X+C (z 23)*a+C (z 24)*b+C (z 25)*g+C (z 26)*d)
  let v := z 0+z 1
  have dx : (X:ℝ[X]).natDegree=1 := natDegree_X
  have da : a.natDegree=2 := by simp [a,←sq]
  have B : Top b 4 v := (top_quad _).mul (top_quad _)
  have db := B.deg
  have G : Top g 8 (v+v) :=
    ((B.small (q:=X) _ (by omega)).small (q:=a) _ (by omega)).mul ((B.small (q:=X) _ (by omega)).small (q:=a) _ (by omega))
  have dg := G.deg
  have D : Top d 12 (v+(v+v)) :=
    ((B.small (q:=X) _ (by omega)).small (q:=a) _ (by omega)).mul (((G.small (q:=X) _ (by omega)).small (q:=a) _ (by omega)).small (q:=b) _ (by omega))
  have dd := D.deg
  have E : Top e 20 ((v+v)+(v+(v+v))) :=
    (((G.small (q:=X) _ (by omega)).small (q:=a) _ (by omega)).small (q:=b) _ (by omega)).mul
    ((((D.small _ (by omega)).small _ (by omega)).small _ (by omega)).small _ (by omega))
  have de := E.deg
  have F : Top f 32 ((v+(v+v))+((v+v)+(v+(v+v)))) :=
    ((((D.small _ (by omega)).small _ (by omega)).small _ (by omega)).small _ (by omega)).mul
    (((((E.small _ (by omega)).small _ (by omega)).small _ (by omega)).small _ (by omega)).small _ (by omega))
  have high : f.coeff 32 = 1 := by rw [← F.deg,coeff_natDegree,F.monic.leadingCoeff]
  have next : f.coeff 31 = 8*v := by
    have eq := F.next
    rw [nextCoeff_of_natDegree_pos (by have := F.deg; omega),F.deg] at eq
    change f.coeff 31 = _ at eq
    rw [eq]; ring
  let r := C (z 27)+C (z 28)*X+C (z 29)*a+C (z 30)*b+C (z 31)*g+C (z 32)*d+C (z 33)*e
  have vanish (i : ℕ) (hi : 20 < i) : r.coeff i = 0 := by
    change (_+C (z 33)*e).coeff i = 0
    repeat' apply add_piece _ _ (by omega)
    exact coeff_eq_zero_of_natDegree_lt (by simp; omega)
  change (r+C (z 34)*f).coeff 32 = _ ∧ (r+C (z 34)*f).coeff 31 = _
  simp [coeff_add,coeff_C_mul,vanish _ (by decide : 20<32),vanish _ (by decide : 20<31),high,next,v]

theorem product20_centered (z : Fin 35 → ℝ)
    (hm : (Rank32.wire .product20 (fun i=>C (z i)) X).coeff 32 = 1)
    (hc : (Rank32.wire .product20 (fun i=>C (z i)) X).coeff 31 = 0) :
    ∃ w : List ℝ, w.length = 14 ∧
      Rank32.wire .product20 (fun i => C (z i)) X =
        wireC z*(wireD z)^2 + linearPart (bBasis (wireC z) (wireD z)) w := by
  have ⟨h,j⟩ := wire_heads z
  have a : z 34 = 1 := h.symm.trans hm
  rw [a,one_mul,hc] at j
  exact product20_fourteen z a (by linarith only [j])

/-- The actual octic and degree-twelve registers satisfy the coefficient
constraint of the inverse, even where the inverse guard vanishes. -/
theorem wire_prefix_coordinates (z : Fin 35 → ℝ) (hz : z 0 + z 1 = 0) :
    ∃ u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ,
    wireC z = oct u v w + low b₀ b₁ b₂ b₄ ∧
    wireD z = twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ := by
  let m := z 0*z 1
  have hb : q4 z = X^4 + C m*X^2 := by
    dsimp only [q4,m]; rw [map_mul]
    have h : C (z 0)+C (z 1) = (0:ℝ[X]) := by rw [← map_add,hz,map_zero]
    linear_combination X^3*h
  let a := m+z 3
  let b := m+z 5
  let u := a+b
  let v := z 2+z 4
  let w := a*z 4+b*z 2
  let k := a*b
  let l := z 2*z 4
  have hg : q8 z = oct u v w + C k*X^4+C l*X^2 := by
    unfold q8; rw [hb]
    simp only [oct,u,v,w,k,l,map_add,map_mul,a,b]; ring
  let s := m+z 7
  let t := z 6
  let A := k+z 10
  let B := l+z 9+z 10*m
  let E := z 8
  have hD : q12 z = (oct u v w+C A*X^4+C B*X^2+C E*X)*(X^4+C s*X^2+C t*X) := by
    unfold q12; rw [hb,hg]
    simp only [A,B,E,s,t,map_add,map_mul]; ring
  let L := z 21
  let q := z 20+L*k
  let r := z 19+z 20*m+L*l
  refine ⟨u,v,w,s,t,z 26,z 11,l+z 12+z 13*m,k+z 13,
    A+u*s+L,v*t+A*s+B+L*u,w*s+A*t+E+L*v,w*t+B*s+q,
    B*t+E*s+L*w,E*t+r,z 18,z 33,?_,?_⟩
  · unfold wireC; rw [hb,hg]; simp only [low,map_add,map_mul]; ring
  · rw [← prefix_expansion]
    unfold wireD; rw [hb,hg,hD]
    simp only [low,q,r,L,map_add,map_mul]; ring

/-- Each actual monic centered product20 wire yields a zero remainder at
parameters of the specified B inverse, without requiring nonzero guards. -/
theorem product20_gives_zero_remainder (z : Fin 35 → ℝ) (p : ℝ[X])
    (hp : p = Rank32.wire .product20 (fun i=>C (z i)) X) (hm : p.coeff 32 = 1)
    (hc : p.coeff 31 = 0) :
    ∃ u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ,
      let c := oct u v w + low b₀ b₁ b₂ b₄
      let d := twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
      (peel (bBasis c d) (p-c*d^2)).2 = 0 := by
  subst p
  have ⟨a,b⟩ := wire_heads z
  have one := a.symm.trans hm
  rw [one,one_mul,hc] at b
  obtain ⟨u,v,w,s,t,b₀,b₁,b₂,b₄,d₈,d₆,d₅,d₄,d₃,d₂,d₁,d₀,hC,hD⟩ :=
    wire_prefix_coordinates z (by linarith only [b])
  refine ⟨u,v,w,s,t,b₀,b₁,b₂,b₄,d₈,d₆,d₅,d₄,d₃,d₂,d₁,d₀,?_⟩
  dsimp only
  apply (bModel_iff _ _ _ ?_ ?_ ?_ ?_).mpr
  · simpa only [← hC, ← hD] using product20_centered z hm hc
  · unfold oct low; monicity!
  · unfold twelve low; monicity!
  · unfold oct low; compute_degree!
  · unfold twelve low; compute_degree!

private theorem peel_high (fs : List ℝ[X]) (p : ℝ[X]) {j : ℕ}
    (high : ∀ f ∈ fs, f.natDegree < j) : (peel fs p).2.coeff j = p.coeff j := by
  have h := congrArg (fun q : ℝ[X] => q.coeff j) (peel_identity fs p)
  simpa only [coeff_add,linearPart_high fs _ _ high,zero_add] using h.symm

private theorem peel_pivots (fs : List ℝ[X]) (p : ℝ[X]) (h : Echelon fs) :
    ∀ f ∈ fs, (peel fs p).2.coeff f.natDegree = 0 := by
  induction fs generalizing p with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨hm,hf,ht⟩ := h
    simp only [List.forall_mem_cons,peel]
    refine ⟨?_,ih _ ht⟩
    simp only [peel_high _ _ hf,coeff_sub,coeff_smul,smul_eq_mul,coeff_natDegree,hm.leadingCoeff,mul_one,sub_self]

private theorem normal_top (u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ) :
    Top (oct u v w + low b₀ b₁ b₂ b₄) 8 0 ∧
    Top (twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀) 12 0 := by
  have Cdeg : (oct u v w + low b₀ b₁ b₂ b₄).natDegree = 8 := by unfold oct low; compute_degree!
  have Ddeg : (twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀).natDegree = 12 := by
    unfold twelve low; compute_degree!
  refine ⟨⟨by unfold oct low; monicity!,Cdeg,?_⟩,⟨by unfold twelve low; monicity!,Ddeg,?_⟩⟩
  · rw [nextCoeff_of_natDegree_pos (by omega),Cdeg]; norm_num [oct,low,coeff_X_pow,coeff_C_mul]
  · rw [nextCoeff_of_natDegree_pos (by omega),Ddeg]; simp only [twelve, low, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]; norm_num

/-- Only these seventeen coefficients can survive monic pivot reduction.
Ten are the rows used in the seven-parameter recovery. -/
def solvedRows : List ℕ := [30,29,27,26,25,23,18,17,15,11]
def sevenRows : List ℕ := [19,10,9,7,6,5,3]

theorem zero_iff_seventeen (p : ℝ[X]) (hp : p.natDegree ≤ 32) (h32 : p.coeff 32=1)
    (h31 : p.coeff 31=0) (u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ) :
    let c := oct u v w + low b₀ b₁ b₂ b₄
    let d := twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
    let r := (peel (bBasis c d) (p-c*d^2)).2
    r = 0 ↔ ∀ i ∈ solvedRows ++ sevenRows, r.coeff i = 0 := by
  let c := oct u v w + low b₀ b₁ b₂ b₄
  let d := twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
  have ⟨C₁,D₁⟩ := normal_top u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
  change Top c 8 0 at C₁
  change Top d 12 0 at D₁
  let r := (peel (bBasis c d) (p-c*d^2)).2
  change r=0 ↔ ∀ i ∈ solvedRows ++ sevenRows, r.coeff i=0
  constructor
  · rintro hr i _; simp [hr]
  · intro checks
    have P : Top (c*d^2) 32 0 := by simpa only [sq,zero_add] using C₁.mul (D₁.mul D₁)
    have hi (j : ℕ) (hj : 30<j) : r.coeff j = 0 := by
      have gt : ∀ f ∈ bBasis c d, f.natDegree<j := by
        norm_num [bBasis,List.forall_mem_cons,natDegree_mul,D₁.monic.ne_zero,C₁.monic.ne_zero,C₁.deg,D₁.deg] <;> omega
      rw [show r.coeff j = (p-c*d^2).coeff j from peel_high _ _ gt,coeff_sub]
      rcases lt_trichotomy j 32 with lt | eq | above
      · have : j=31 := by omega
        subst j
        have nx := P.next
        rw [nextCoeff_of_natDegree_pos (by have := P.deg; omega),P.deg] at nx
        simpa [h31] using congrArg (fun a : ℝ => 0-a) nx
      · subst j; rw [h32, ← P.deg,coeff_natDegree,P.monic.leadingCoeff,sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt above),
            coeff_eq_zero_of_natDegree_lt (by rw [P.deg]; exact above),sub_self]
    have piv := peel_pivots (bBasis c d) (p-c*d^2) (bBasis_echelon c d C₁.monic D₁.monic C₁.deg D₁.deg)
    change ∀ f ∈ bBasis c d, r.coeff f.natDegree=0 at piv
    norm_num [bBasis,List.forall_mem_cons,natDegree_mul,C₁.monic.ne_zero,D₁.monic.ne_zero,C₁.deg,D₁.deg] at piv
    simp only [solvedRows,sevenRows,List.cons_append,List.nil_append,List.forall_mem_cons] at checks
    ext j
    rw [coeff_zero]
    by_cases hj : 30<j
    · exact hi j hj
    · have le : j ≤ 30 := by omega
      rcases piv with ⟨h28,h24,h22,h21,h20,h16,h14,h13,h12,h8,h4,h2,h1,h0⟩
      rcases checks with ⟨h30,h29,h27,h26,h25,h23,h18,h17,h15,h11,h19,h10,h9,h7,h6,h5,h3,_⟩
      interval_cases j <;> assumption

/-- Base and the five pivots of degree at least 20, collected in the quartic H. -/
def highBlock (c d : ℝ[X]) (a : ℝ) (H : ℝ[X]) : ℝ[X] :=
  c*d^2 + C a*c^2*d + d*c*H

set_option maxHeartbeats 1200000 in
/-- A change by 2k in c1 has only one leading error, at degree 19.
Q is the monic quartic quotient of D by C, E its degree-at-most-six
remainder, M=XQ−T, and T=tX²+qX. H' records the compensating changes
to the degree-22 and degree-21 pivot weights. -/
private theorem shift_low (c d Q E M T H H' : ℝ[X]) (a k : ℝ)
    (hc : c.natDegree ≤ 8) (hd : d.natDegree ≤ 12) (he : E.natDegree ≤ 6)
    (hm : M.natDegree ≤ 5) (ht : T.natDegree ≤ 2) (hh : H'.natDegree ≤ 4)
    (de : d = c*Q+E) (me : M = X*Q-T) (shape : H' = H-2*C k*T-3*C a*C k*X) :
    (highBlock (c+2*C k*X) (d-C k*M) a H' - highBlock c d a H - 2*C k*X*d*E).natDegree ≤ 18 := by
  have rest :
      highBlock (c+2*C k*X) (d-C k*M) a H' - highBlock c d a H - 2*C k*X*d*E =
      C a*C k*c*(X*E+c*T) +
      (C k^2*c*M^2 - 4*C k^2*X*d*M + 2*C k^3*X*M^2) +
      C a*(4*C k^2*X^2*d - 4*C k^2*c*X*M - 4*C k^3*X^2*M) +
      (2*C k*X*d-C k*M*c-2*C k^2*M*X)*H' := by
    rw [de,me,shape]
    simp only [highBlock]; ring
  rw [rest]
  repeat' apply (natDegree_add_le ..).trans (max_le ?_ ?_)
  all_goals compute_degree <;> omega

/-- For a monic degree-twelve register, the
coefficient in degree 19 changes by twice k times the sixth remainder
coefficient. All higher coefficients are invariant under this coordinated
change of source and high readout weights. -/
theorem shift_high_coeff (c d Q E M T H H' : ℝ[X]) (a k : ℝ)
    (hc : c.natDegree ≤ 8) (hd : d.natDegree ≤ 12) (lead : d.coeff 12 = 1)
    (he : E.natDegree ≤ 6) (hm : M.natDegree ≤ 5) (ht : T.natDegree ≤ 2)
    (hh : H'.natDegree ≤ 4) (de : d = c*Q+E) (me : M = X*Q-T)
    (shape : H' = H-2*C k*T-3*C a*C k*X) (j : ℕ) (hj : 19 ≤ j) :
    (highBlock (c+2*C k*X) (d-C k*M) a H').coeff j - (highBlock c d a H).coeff j =
      if j=19 then 2*k*E.coeff 6 else 0 := by
  have low := shift_low c d Q E M T H H' a k hc hd he hm ht hh de me shape
  have eq := coeff_eq_zero_of_natDegree_lt (low.trans_lt (show 18<j by omega))
  simp only [coeff_sub] at eq
  have id : 2*C k*X*d*E = C (2*k)*(X*(d*E)) := by simp only [map_mul,map_ofNat]; ring
  rw [id,coeff_C_mul] at eq
  by_cases e : j=19
  · subst j
    have hdE : (d*E).coeff (12+6) = d.coeff 12 * E.coeff 6 :=
      coeff_mul_add_eq_of_natDegree_le hd he
    rw [show (19:ℕ)=18+1 by decide,coeff_X_mul,hdE,lead,one_mul] at eq
    simp; linarith only [eq]
  · have h : (X*(d*E)).natDegree ≤ 19 := by compute_degree <;> omega
    rw [coeff_eq_zero_of_natDegree_lt (h.trans_lt (by omega)),mul_zero,sub_zero] at eq
    simpa only [if_neg e] using eq

private def firstFive (c d : ℝ[X]) : List ℝ[X] :=
  [d*(c*c),d*(c*X^4),d*(c*X^2),d*(c*X),d*c]

private def lastNine (c d : ℝ[X]) : List ℝ[X] :=
  [d*X^4,d*X^2,d*X,d,c,X^4,X^2,Polynomial.X,1]

private theorem peel_append (xs ys : List ℝ[X]) (p : ℝ[X]) :
    (peel (xs++ys) p).2 = (peel ys (peel xs p).2).2 := by
  induction xs generalizing p with
  | nil => rfl
  | cons f xs ih => exact ih _

private theorem high_remainder (c d p : ℝ[X]) (hc : c.Monic) (hd : d.Monic)
    (dc : c.natDegree = 8) (dd : d.natDegree = 12) (j : ℕ) (hj : 19≤j) :
    (peel (bBasis c d) (p-c*d^2)).2.coeff j =
      (peel (firstFive c d) (p-c*d^2)).2.coeff j := by
  rw [show bBasis c d = firstFive c d ++ lastNine c d by rfl,peel_append]
  apply peel_high
  norm_num [lastNine,List.forall_mem_cons,natDegree_mul,hc.ne_zero,hd.ne_zero,dc,dd] <;> omega

private theorem high_identity (c d : ℝ[X]) (a b e f g : ℝ) :
    highBlock c d a (low g f e b) =
    c*d^2+linearPart (firstFive c d) [a,b,e,f,g] := by
  simp only [highBlock,low,firstFive,linearPart,smul_eq_C_mul]; ring

private theorem five_weights (c d p : ℝ[X]) :
    ∃ a b e f g : ℝ, (peel (firstFive c d) (p-c*d^2)).2 = p-highBlock c d a (low g f e b) := by
  generalize h : peel (firstFive c d) (p-c*d^2) = z
  have hl : z.1.length = 5 := by rw [← h]; exact peel_length ..
  obtain ⟨cs,r⟩ := z
  change cs.length=5 at hl
  rcases cs with _ | ⟨a,cs⟩ <;> simp at hl
  rcases cs with _ | ⟨b,cs⟩ <;> simp at hl
  rcases cs with _ | ⟨e,cs⟩ <;> simp at hl
  rcases cs with _ | ⟨f,cs⟩ <;> simp at hl
  rcases cs with _ | ⟨g,cs⟩ <;> simp at hl
  subst cs
  refine ⟨a,b,e,f,g,?_⟩
  have eq := peel_identity (firstFive c d) (p-c*d^2)
  rw [h] at eq
  rw [high_identity]
  dsimp only at eq ⊢
  linear_combination -eq

private theorem peel_fixed (fs : List ℝ[X]) (wc : List ℝ) (r : ℝ[X]) (hf : Echelon fs)
    (len : wc.length = fs.length) (hr : ∀ f ∈ fs, r.coeff f.natDegree = 0) :
    (peel fs (linearPart fs wc + r)).2 = r := by
  induction fs generalizing wc with
  | nil => obtain rfl : wc=[] := List.length_eq_zero_iff.mp len; simp [linearPart,peel]
  | cons f fs ih =>
    obtain ⟨hm,high,tail⟩ := hf
    cases wc with
    | nil => simp at len
    | cons a w =>
      have top : (a • f + linearPart fs w + r).coeff f.natDegree = a := by
        simp [linearPart_high fs w _ high,coeff_natDegree,hm.leadingCoeff,smul_eq_mul,hr f (by simp)]
      simp only [linearPart,peel,top]
      rw [show a • f + linearPart fs w + r - a • f = linearPart fs w+r by abel]
      exact ih w tail (by simpa using len) (fun g hg => hr g (by simp [hg]))

private theorem first_echelon (c d : ℝ[X]) (hc : c.Monic) (hd : d.Monic)
    (dc : c.natDegree=8) (dd : d.natDegree=12) : Echelon (firstFive c d) := by
  norm_num [firstFive,Echelon,List.forall_mem_cons,Monic.mul,Monic.pow,monic_X,hc,hd,
    natDegree_mul,hc.ne_zero,hd.ne_zero,dc,dd]

private theorem five_remainder (c d p : ℝ[X]) (a b e f g : ℝ) (hc : c.Monic) (hd : d.Monic)
    (dc : c.natDegree=8) (dd : d.natDegree=12)
    (fit : ∀ v ∈ firstFive c d, (p-highBlock c d a (low g f e b)).coeff v.natDegree=0) :
    (peel (firstFive c d) (p-c*d^2)).2 = p-highBlock c d a (low g f e b) := by
  have eq : p-c*d^2 = linearPart (firstFive c d) [a,b,e,f,g]+(p-highBlock c d a (low g f e b)) := by
    rw [high_identity]; abel
  conv_lhs => rw [eq]
  exact peel_fixed _ _ _ (first_echelon c d hc hd dc dd) rfl fit

/-- The literal pivot-remainder coefficients above degree eighteen under a
change of c1, with D refitted in degrees five and three. -/
theorem shift_remainder (p c d Q E M : ℝ[X]) (q t k : ℝ)
    (hc : c.Monic) (hd : d.Monic) (dc : c.natDegree=8) (dd : d.natDegree=12)
    (he : E.natDegree ≤ 6) (hm : M.natDegree ≤ 5)
    (de : d=c*Q+E) (me : M=X*Q-(C t*X^2+C q*X)) (j : ℕ) (hj : 19 ≤ j) :
    let c' := c+2*C k*X
    let d' := d-C k*M
    (peel (bBasis c' d') (p-c'*d'^2)).2.coeff j =
      (peel (bBasis c d) (p-c*d^2)).2.coeff j - if j=19 then 2*k*E.coeff 6 else 0 := by
  let c' := c+2*C k*X
  let d' := d-C k*M
  change (peel (bBasis c' d') (p-c'*d'^2)).2.coeff j = _
  have cl : (2*C k*X).natDegree < c.natDegree := by rw [dc]; compute_degree!
  have dl : (-(C k*M)).natDegree < d.natDegree := by rw [dd,natDegree_neg]; compute_degree <;> omega
  have hc' : c'.Monic := hc.add_of_left (degree_lt_degree cl)
  have hd' : d'.Monic := by simpa [d',sub_eq_add_neg] using hd.add_of_left (degree_lt_degree dl)
  have dc' : c'.natDegree=8 := (natDegree_add_eq_left_of_natDegree_lt cl).trans dc
  have dd' : d'.natDegree=12 := by simpa [d',sub_eq_add_neg] using (natDegree_add_eq_left_of_natDegree_lt dl).trans dd
  obtain ⟨a,b,e,f,g,base⟩ := five_weights c d p
  let H := low g f e b
  let H' := low g (f-2*k*q-3*a*k) (e-2*k*t) b
  let T := C t*X^2+C q*X
  have corr : H'=H-2*C k*T-3*C a*C k*X := by
    simp only [H',H,T,low,map_add,map_sub,map_mul,map_ofNat]; ring
  have lead : d.coeff 12=1 := by rw [← dd,coeff_natDegree,hd.leadingCoeff]
  have diff (i : ℕ) (hi : 19 ≤ i) :
      (highBlock c' d' a H').coeff i - (highBlock c d a H).coeff i =
        if i=19 then 2*k*E.coeff 6 else 0 :=
    shift_high_coeff c d Q E M T H H' a k dc.le dd.le lead he hm
      (by dsimp only [T]; compute_degree!) (by dsimp only [H',low]; compute_degree!) de me corr i hi
  have old := peel_pivots (firstFive c d) (p-c*d^2) (first_echelon c d hc hd dc dd)
  rw [base] at old
  norm_num [firstFive,List.forall_mem_cons,natDegree_mul,hc.ne_zero,hd.ne_zero,dc,dd,coeff_sub,sub_eq_zero] at old
  have fit : ∀ v ∈ firstFive c' d', (p-highBlock c' d' a H').coeff v.natDegree=0 := by
    norm_num [firstFive,List.forall_mem_cons,natDegree_mul,hc'.ne_zero,hd'.ne_zero,dc',dd',coeff_sub,sub_eq_zero]
    rcases old with ⟨h28,h24,h22,h21,h20⟩
    have same (i : ℕ) (hi : 20 ≤ i) :
        (highBlock c d a H).coeff i = (highBlock c' d' a H').coeff i := by
      have h := diff i (by omega)
      rw [if_neg (by omega : i ≠ 19),sub_eq_zero] at h
      exact h.symm
    exact ⟨h28.trans (same 28 (by decide)),h24.trans (same 24 (by decide)),
      h22.trans (same 22 (by decide)),h21.trans (same 21 (by decide)),h20.trans (same 20 (by decide))⟩
  have changed := five_remainder c' d' p a b (e-2*k*t) (f-2*k*q-3*a*k) g hc' hd' dc' dd' fit
  rw [high_remainder c' d' p hc' hd' dc' dd' j hj,changed,high_remainder c d p hc hd dc dd j hj,base]
  simp only [coeff_sub]
  change p.coeff j-(highBlock c' d' a H').coeff j = p.coeff j-(highBlock c d a H).coeff j-_
  linarith only [diff j hj]

def tSix (u v s t b₂ b₄ d₈ d₆ : ℝ) : ℝ :=
  d₆-b₂-b₄*s-v*t-u*(d₈-b₄-u*s)

/-- The degree-19 elimination for the actual coefficient parametrization.
At the indicated shift z the six higher solved rows also retain their
values, since the displayed identity holds at every j ≥ 19. -/
theorem c1_shift (p : ℝ[X]) (u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ z : ℝ)
    (j : ℕ) (hj : 19 ≤ j) :
    let c := oct u v w + low b₀ b₁ b₂ b₄
    let d := twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
    let c' := oct u v w + low b₀ (b₁+z) b₂ b₄
    let d' := twelve u v w s t d₈ d₆ (d₅-z/2) d₄ (d₃-s*z/2) d₂ d₁ d₀
    (peel (bBasis c' d') (p-c'*d'^2)).2.coeff j =
      (peel (bBasis c d) (p-c*d^2)).2.coeff j - if j=19 then z*tSix u v s t b₂ b₄ d₈ d₆ else 0 := by
  let c := oct u v w + low b₀ b₁ b₂ b₄
  let d := twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
  let q := d₈-b₄-u*s
  let Q : ℝ[X] := X^4+C s*X^2+C t*X+C q
  let M : ℝ[X] := X^5+C s*X^3
  let E : ℝ[X] := C (tSix u v s t b₂ b₄ d₈ d₆)*X^6 +
    C (d₅-b₁-w*s-b₄*t-v*q)*X^5+C (d₄-b₀-b₂*s-w*t-b₄*q)*X^4+
    C (d₃-b₁*s-b₂*t-w*q)*X^3+C (d₂-b₀*s-b₁*t-b₂*q)*X^2+
    C (d₁-b₀*t-b₁*q)*X+C (d₀-b₀*q)
  have de : d=c*Q+E := by
    simp only [d,c,oct,low,twelve,E,Q,q,tSix,map_sub,map_add,map_mul]; ring
  have me : M=X*Q-(C t*X^2+C q*X) := by dsimp only [M,Q]; ring
  have ⟨ch,dh⟩ := normal_top u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
  have shift := shift_remainder p c d Q E M q t (z/2) ch.monic dh.monic ch.deg dh.deg
    (by dsimp only [E]; compute_degree!) (by dsimp only [M]; compute_degree!) de me j hj
  have eu : E.coeff 6=tSix u v s t b₂ b₄ d₈ d₆ := by
    dsimp only [E]; simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have h2 : 2*C (z/2) = (C z : ℝ[X]) := by rw [← map_ofNat (f:=C) 2,← map_mul]; congr 1; ring
  have ec : c+2*C (z/2)*X = oct u v w+low b₀ (b₁+z) b₂ b₄ := by
    rw [h2]; simp only [c,low,map_add]; ring
  have ed : d-C (z/2)*M = twelve u v w s t d₈ d₆ (d₅-z/2) d₄ (d₃-s*z/2) d₂ d₁ d₀ := by
    have ez : s*z/2=s*(z/2) := by ring
    simp only [d,M,twelve,ez,map_sub,map_mul]; ring
  dsimp only at shift ⊢
  rw [ec,ed,eu,show 2*(z/2)=z by ring] at shift
  exact shift

/-- Evaluation on the explicit centered B coordinates. -/
def residual (p : ℝ[X]) (u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ) : ℝ[X] :=
  let c := oct u v w + low b₀ b₁ b₂ b₄
  let d := twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
  (peel (bBasis c d) (p-c*d^2)).2

/-- Exactly one value of c1 cancels row 19 when the slope is nonzero. -/
theorem c1_zero_iff (p : ℝ[X]) (u v w s t b₀ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ z : ℝ)
    (ht : tSix u v s t b₂ b₄ d₈ d₆ ≠ 0) :
    (residual p u v w s t b₀ z b₂ b₄ d₈ d₆ (d₅-z/2) d₄ (d₃-s*z/2) d₂ d₁ d₀).coeff 19 = 0 ↔
    z = (residual p u v w s t b₀ 0 b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀).coeff 19 /
        tSix u v s t b₂ b₄ d₈ d₆ := by
  have step := c1_shift p u v w s t b₀ 0 b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ z 19 le_rfl
  simp only [zero_add,if_true] at step
  unfold residual
  rw [step,sub_eq_zero,eq_div_iff ht]
  exact eq_comm

/-- The prefix guard read directly from an actual pair of normalized registers. -/
def guardAt (c d : ℝ[X]) : ℝ :=
  c.coeff 3+2*d.coeff 10*d.coeff 9-3*c.coeff 6*d.coeff 9-
    3*c.coeff 5*d.coeff 10+4*c.coeff 6*c.coeff 5

private theorem guard_normal (u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ) :
    guardAt (oct u v w+low b₀ b₁ b₂ b₄) (twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀) =
      prefixDelta u v w s t := by
  rw [prefixDelta_eq]
  simp only [guardAt,oct,low,twelve,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C,coeff_X]
  norm_num

private def nzRow (g : ℝ[X]) (b e f l : ℝ) : ℝ[X] :=
  C b*X+C e*(X*X)+C f*X^4+C l*g

private theorem toRow {g p : ℝ[X]} (hp : p ∈ W5 g) :
    ∃ a b e f l : ℝ, p=C a+nzRow g b e f l := by
  obtain ⟨a,b,e,f,l,eq⟩ := repr5 hp
  refine ⟨a,b,e,f,l,?_⟩
  rw [eq]; simp only [low,nzRow,sq]; abel

private theorem rowMem (g : ℝ[X]) (b e f l : ℝ) : nzRow g b e f l ∈ W5 g := by
  obtain ⟨_,hx,h₂,h₄,hg⟩ := inW5 g
  have hh : (X*X:ℝ[X]) ∈ W5 g := by simpa only [sq] using h₂
  unfold nzRow; bmem

private theorem compile_last {p c d g f u v r : ℝ[X]} (k j : ℝ)
    (hc : c ∈ W5 g) (hf : f ∈ W5 g) (hu : u ∈ W5 g) (hv : v ∈ W5 g) (hr : r ∈ W5 g)
    (hp : p = c*(d+f+C j)^2+(d+f+C j)*(c*u+v)+r) :
    ∃ u₁ u₂ u₄ uc v₁ v₂ v₄ vc r₀ r₁ r₂ r₄ rc a : ℝ,
    let e := (c-C k)*(d+nzRow g u₁ u₂ u₄ uc)
    p = C r₀+nzRow g r₁ r₂ r₄ rc + C a*d + C j*e +
      (d+f)*(e+nzRow g v₁ v₂ v₄ vc+C k*d) := by
  have h₀ := (inW5 g).1
  obtain ⟨u₀,u₁,u₂,u₄,uc,hU⟩ := toRow ((W5 g).add_mem ((W5 g).add_mem hf (scalarMem _ h₀)) hu)
  let U := nzRow g u₁ u₂ u₄ uc
  obtain ⟨v₀,v₁,v₂,v₄,vc,hV⟩ := toRow ((W5 g).add_mem
    ((W5 g).add_mem (scaled k (rowMem g u₁ u₂ u₄ uc)) (scaled u₀ hc)) hv)
  let V := nzRow g v₁ v₂ v₄ vc
  obtain ⟨r₀,r₁,r₂,r₄,rc,hR⟩ := toRow ((W5 g).add_mem ((W5 g).add_mem hr
    (scaled j (rowMem g v₁ v₂ v₄ vc))) (scaled v₀ ((W5 g).add_mem hf (scalarMem _ h₀))))
  change f+C j+u=C u₀+U at hU
  change C k*U+C u₀*c+v=C v₀+V at hV
  change r+C j*V+C v₀*(f+C j)=_ at hR
  refine ⟨u₁,u₂,u₄,uc,v₁,v₂,v₄,vc,r₀,r₁,r₂,r₄,rc,j*k+v₀,?_⟩
  rw [hp,← hR,map_add,map_mul]
  change _ = _ + C j*((c-C k)*(d+U)) + (d+f)*((c-C k)*(d+U)+V+C k*d)
  linear_combination (c*(d+f+C j))*hU + (d+f+C j)*hV

/-- The inverse constructs weights in the actual 35-parameter product20
wire and recovers exactly the specified octic and degree-twelve registers. -/
theorem wire_of_peel_zero (p : ℝ[X]) (u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ)
    (hΔ : prefixDelta u v w s t ≠ 0)
    (hr : (residual p u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀)=0) :
    ∃ z : Fin 35 → ℝ, p = Rank32.wire .product20 (fun i => C (z i)) X ∧
      wireC z=oct u v w+low b₀ b₁ b₂ b₄ ∧
      wireD z=twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ ∧ z 34=1 ∧ z 0+z 1=0 := by
  obtain ⟨A,B,E,L,l₀,l₁,l₂,l₄,pre⟩ := prefix_section _ _ _ _ _ _ _ _ _ _ _ _ _ hΔ
  obtain ⟨a,b,e,f,m,n,octeq⟩ := octic_gate u v w
  let h := oct u v w
  let g := h+C m*X^4+C n*X^2
  let c := h+low b₀ b₁ b₂ b₄
  let d := (h+C A*X^4+C B*X^2+C E*X)*(X^4+C s*X^2+C t*X)
  let off := nzRow g l₁ (l₂-L*n) (l₄-L*m) L
  let D := twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
  have eD : D=d+off+C l₀ := by
    change D=d+C L*h+low l₀ l₁ l₂ l₄ at pre
    rw [pre]; simp only [off,nzRow,g,low,map_sub,map_mul,sq]; ring
  have eC : c-C b₀ = g+C b₁*X+C (b₂-n)*(X*X)+C (b₄-m)*X^4 := by
    simp only [c,g,low,map_sub,sq]; ring
  obtain ⟨h₀,hx,h₂,h₄,hg⟩ := inW5 g
  have hxx : (X*X:ℝ[X]) ∈ W5 g := by simpa only [sq] using h₂
  have cm : c ∈ W5 g := by
    rw [show c=(c-C b₀)+C b₀ by abel,eC]; bmem
  have ⟨cc,dd⟩ := normal_top u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
  change (peel (bBasis c D) (p-c*D^2)).2=0 at hr
  obtain ⟨ws,_,eq⟩ := (bModel_iff p c D cc.monic dd.monic cc.deg dd.deg).mp hr
  obtain ⟨U,hU,V,hV,R,hR,read⟩ := bReadout h₀ hx h₂ h₄ cm (d:=D) ws
  rw [read,eD] at eq
  have pn : p=c*(d+off+C l₀)^2+(d+off+C l₀)*(c*U+V)+R := by rw [eq]; abel
  obtain ⟨u₁,u₂,u₄,uc,v₁,v₂,v₄,vc,r₀,r₁,r₂,r₄,rc,z₃₂,finalEq⟩ :=
    compile_last b₀ l₀ cm (rowMem g l₁ (l₂-L*n) (l₄-L*m) L) hU hV hR pn
  let z : Fin 35 → ℝ := ![0,0,a,b,e,f,t,s,E,B-n,A-m,b₁,b₂-n,b₄-m,
    u₁,u₂,u₄,uc,l₁,l₂-L*n,l₄-L*m,L,v₁,v₂,v₄,vc,b₀,r₀,r₁,r₂,r₄,rc,z₃₂,l₀,1]
  have z4 : q4 z = X^4 := by change (X*X+C 0*X)*(X*X+C 0*X)=_; simp; ring
  have z8 : q8 z=g := by
    change (q4 z+C a*X+C b*(X*X))*(q4 z+C e*X+C f*(X*X))=_
    rw [z4,← sq]; exact octeq
  have z12 : q12 z=d := by
    change (q4 z+C t*X+C s*(X*X))*(q8 z+C E*X+C (B-n)*(X*X)+C (A-m)*q4 z)=_
    rw [z4,z8]
    simp only [g,d,map_sub,sq]; ring
  refine ⟨z,?_,?_,?_,rfl,show (0:ℝ)+0=0 by norm_num⟩
  · change p=C r₀+C r₁*X+C r₂*(X*X)+C r₄*q4 z+C rc*q8 z+C z₃₂*q12 z+
      C l₀*((q8 z+C b₁*X+C (b₂-n)*(X*X)+C (b₄-m)*q4 z)*
      (q12 z+C u₁*X+C u₂*(X*X)+C u₄*q4 z+C uc*q8 z))+
      C 1*((q12 z+C l₁*X+C (l₂-L*n)*(X*X)+C (l₄-L*m)*q4 z+C L*q8 z)*
      ((q8 z+C b₁*X+C (b₂-n)*(X*X)+C (b₄-m)*q4 z)*
      (q12 z+C u₁*X+C u₂*(X*X)+C u₄*q4 z+C uc*q8 z)+
      C v₁*X+C v₂*(X*X)+C v₄*q4 z+C vc*q8 z+C b₀*q12 z))
    rw [z4,z8,z12,← eC,map_one,one_mul]
    simpa only [nzRow,off,add_assoc] using finalEq
  · change q8 z+C b₁*X+C (b₂-n)*(X*X)+C (b₄-m)*q4 z+C b₀=c
    rw [z8,z4,← eC]; abel
  · change q12 z+C l₁*X+C (l₂-L*n)*(X*X)+C (l₄-L*m)*q4 z+C L*q8 z+C l₀=D
    rw [z12,z4,z8,eD]; dsimp only [off,nzRow]; abel

/-- The projected guard is existential in weights. A target may have other
representations with a vanishing guard. -/
def GuardedProduct20 (p : ℝ[X]) : Prop :=
  ∃ z : Fin 35 → ℝ, p=Rank32.wire .product20 (fun i=>C (z i)) X ∧ guardAt (wireC z) (wireD z) ≠ 0

def GuardedEffective (p : ℝ[X]) : Prop :=
  ∃ u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ,
    prefixDelta u v w s t ≠ 0 ∧ residual p u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ = 0

theorem guarded_product20_iff (p : ℝ[X]) (hm : p.coeff 32=1) (hc : p.coeff 31=0) :
    GuardedProduct20 p ↔ GuardedEffective p := by
  constructor
  · rintro ⟨z,rfl,guard⟩
    have ⟨a,b⟩ := wire_heads z
    have one := a.symm.trans hm
    rw [one,one_mul,hc] at b
    obtain ⟨u,v,w,s,t,b₀,b₁,b₂,b₄,d₈,d₆,d₅,d₄,d₃,d₂,d₁,d₀,hC,hD⟩ :=
      wire_prefix_coordinates z (by linarith only [b])
    rw [hC,hD,guard_normal] at guard
    refine ⟨u,v,w,s,t,b₀,b₁,b₂,b₄,d₈,d₆,d₅,d₄,d₃,d₂,d₁,d₀,guard,?_⟩
    have ⟨c,d⟩ := normal_top u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
    apply (bModel_iff _ _ _ c.monic d.monic c.deg d.deg).mpr
    simpa only [← hC,← hD] using product20_centered z hm hc
  · rintro ⟨u,v,w,s,t,b₀,b₁,b₂,b₄,d₈,d₆,d₅,d₄,d₃,d₂,d₁,d₀,guard,h⟩
    obtain ⟨z,eq,hC,hD,_,_⟩ := wire_of_peel_zero p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ guard h
    exact ⟨z,eq,by rwa [hC,hD,guard_normal]⟩

/-- Removing Δ=0 from the *source of the B chart* preserves its closure in
the ordinary topology on all 33 real coefficient coordinates. -/
def centeredBOutputs : Set (Fin 33 → ℝ) :=
  {y | ∃ z : Fin 35 → ℝ, z 34=1 ∧ z 0+z 1=0 ∧
    ∀ i : Fin 33, y i=(Rank32.wire .product20 (fun i=>C (z i)) X).coeff i}

def guardedBOutputs : Set (Fin 33 → ℝ) :=
  {y | ∃ p : ℝ[X], GuardedEffective p ∧ ∀ i : Fin 33, y i=p.coeff i}

private theorem approachable (u v w s t : ℝ) :
    (0:ℝ) ∈ closure {e : ℝ | prefixDelta u v w (s+e) (t+e) ≠ 0} := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have witness (x : ℝ) (hx : 0<x) (le : x<ε) (nz : prefixDelta u v w (s+x) (t+x) ≠ 0) :
      ∃ y ∈ {e : ℝ | prefixDelta u v w (s+e) (t+e) ≠ 0}, dist 0 y < ε :=
    ⟨x,nz,by simpa only [Real.dist_eq,zero_sub,abs_neg,abs_of_pos hx] using le⟩
  by_cases a : prefixDelta u v w (s+ε/4) (t+ε/4) = 0
  · by_cases b : prefixDelta u v w (s+ε/2) (t+ε/2) = 0
    · apply witness (3*ε/4) (by linarith) (by linarith)
      intro c
      unfold prefixDelta at a b c
      have eq : ε^2/4=0 := by linear_combination a-2*b+c
      nlinarith [sq_pos_of_pos hε]
    · exact witness _ (by linarith) (by linarith) b
  · exact witness _ (by linarith) (by linarith) a

theorem closure_guardedBOutputs : closure guardedBOutputs = closure centeredBOutputs := by
  apply le_antisymm
  · apply closure_mono
    rintro y ⟨p,⟨u,v,w,s,t,b₀,b₁,b₂,b₄,d₈,d₆,d₅,d₄,d₃,d₂,d₁,d₀,guard,hr⟩,ey⟩
    obtain ⟨z,eq,_,_,one,center⟩ := wire_of_peel_zero p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ guard hr
    exact ⟨z,one,center,fun i => (ey i).trans (congrArg (fun q : ℝ[X] => q.coeff i) eq)⟩
  · apply closure_minimal _ isClosed_closure
    rintro y ⟨z,one,center,ey⟩
    let p : ℝ[X] := Rank32.wire .product20 (fun i=>C (z i)) X
    have ⟨top,sub⟩ := wire_heads z
    have p32 : p.coeff 32=1 := top.trans one
    have p31 : p.coeff 31=0 := by simpa only [center,mul_zero] using sub
    obtain ⟨u,v,w,s,t,b₀,b₁,b₂,b₄,d₈,d₆,d₅,d₄,d₃,d₂,d₁,d₀,hr⟩ :=
      product20_gives_zero_remainder z p rfl p32 p31
    let c := oct u v w+low b₀ b₁ b₂ b₄
    let d := twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
    have ⟨ch,dh⟩ := normal_top u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
    change (peel (bBasis c d) (p-c*d^2)).2=0 at hr
    obtain ⟨weights,_,rep⟩ := (bModel_iff p c d ch.monic dh.monic ch.deg dh.deg).mp hr
    obtain ⟨h₀,hx,h₂,h₄,hm⟩ := inW5 c
    obtain ⟨U,hU,V,hV,R,hR,final⟩ := bReadout h₀ hx h₂ h₄ hm (d:=d) weights
    rw [final] at rep
    let A : ℝ[X] := X^10+X^9+C (u+v)*X^7
    let D (e : ℝ) := d+C e*A
    let F (e : ℝ) := c*(D e)^2+D e*(c*U+V)+R
    let coord (e : ℝ) (i : Fin 33) := (F e).coeff i
    have atZero : coord 0=y := by
      funext i
      change (F 0).coeff i=y i
      rw [ey i]; change (F 0).coeff i=p.coeff i
      rw [rep]; simp [F,D,add_assoc]
    have expand (e : ℝ) : F e = p+C e*(2*c*d*A+A*(c*U+V))+C (e^2)*(c*A^2) := by
      rw [rep]; simp only [F,D,map_pow]; ring
    have cont : Continuous coord := by
      apply continuous_pi
      intro i
      change Continuous fun e => (F e).coeff i
      simp_rw [expand,coeff_add,coeff_C_mul]
      fun_prop
    let S := {e : ℝ | prefixDelta u v w (s+e) (t+e) ≠ 0}
    have incl : coord '' S ⊆ guardedBOutputs := by
      rintro _ ⟨e,he,rfl⟩
      refine ⟨F e,⟨u,v,w,s+e,t+e,b₀,b₁,b₂,b₄,d₈,d₆,d₅,d₄,d₃,d₂,d₁,d₀,he,?_⟩,fun _=>rfl⟩
      have equalD : twelve u v w (s+e) (t+e) d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀=D e := by
        simp only [D,d,A,twelve,map_add,map_mul]; ring
      have ⟨cm,dm⟩ := normal_top u v w (s+e) (t+e) b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
      apply (bModel_iff _ _ _ cm.monic dm.monic cm.deg dm.deg).mpr
      rw [equalD]
      exact fourteen hU hV hR rfl
    rw [← atZero]
    apply closure_mono incl
    apply image_closure_subset_closure_image cont
    exact ⟨0,approachable u v w s t,rfl⟩

/-! ### Changes to the octic constant and the two low degree-twelve weights -/

structure BPoint where
  u : ℝ
  v : ℝ
  w : ℝ
  s : ℝ
  t : ℝ
  b₀ : ℝ
  b₁ : ℝ
  b₂ : ℝ
  b₄ : ℝ
  d₈ : ℝ
  d₆ : ℝ
  d₅ : ℝ
  d₄ : ℝ
  d₃ : ℝ
  d₂ : ℝ
  d₁ : ℝ
  d₀ : ℝ

namespace BPoint
def c (x : BPoint) := oct x.u x.v x.w + low x.b₀ x.b₁ x.b₂ x.b₄
def d (x : BPoint) := twelve x.u x.v x.w x.s x.t x.d₈ x.d₆ x.d₅ x.d₄ x.d₃ x.d₂ x.d₁ x.d₀
def rem (x : BPoint) (p : ℝ[X]) := (peel (bBasis x.c x.d) (p-x.c*x.d^2)).2
def coeffA (x : BPoint) (p : ℝ[X]) := (p-x.c*x.d^2).coeff 28
def delta (x : BPoint) := prefixDelta x.u x.v x.w x.s x.t
def q (x : BPoint) := x.d₈-x.b₄-x.u*x.s
def quartic (x : BPoint) := X^4+C x.s*X^2+C x.t*X+C x.q
def e (x : BPoint) := x.d-x.c*x.quartic
def lambda (x : BPoint) := x.e.coeff 3+(x.s-x.u)*x.e.coeff 5+(x.t-x.v)*x.e.coeff 6

theorem topPair (x : BPoint) : Top x.c 8 0 ∧ Top x.d 12 0 := normal_top ..

private theorem dtable (x : BPoint) :
    x.d.coeff 12=1 ∧ x.d.coeff 11=0 ∧ x.d.coeff 10=x.u+x.s ∧ x.d.coeff 9=x.v+x.t := by
  simp only [d,twelve,low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num

private theorem ctable (x : BPoint) :
    x.c.coeff 8=1 ∧ x.c.coeff 7=0 ∧ x.c.coeff 6=x.u ∧ x.c.coeff 5=x.v := by
  simp only [c,oct,low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num

private theorem eform (x : BPoint) :
    x.e = C (x.d₆-x.b₂-x.b₄*x.s-x.v*x.t-x.u*x.q)*X^6 +
    C (x.d₅-x.b₁-x.w*x.s-x.b₄*x.t-x.v*x.q)*X^5+C (x.d₄-x.b₀-x.b₂*x.s-x.w*x.t-x.b₄*x.q)*X^4+
    C (x.d₃-x.b₁*x.s-x.b₂*x.t-x.w*x.q)*X^3+C (x.d₂-x.b₀*x.s-x.b₁*x.t-x.b₂*x.q)*X^2+
    C (x.d₁-x.b₀*x.t-x.b₁*x.q)*X+C (x.d₀-x.b₀*x.q) := by
  simp only [e,d,c,quartic,q,oct,low,twelve,map_sub,map_add,map_mul]; ring

theorem eDegree (x : BPoint) : x.e.natDegree ≤ 6 := by rw [eform]; compute_degree!

theorem eSix (x : BPoint) : x.e.coeff 6=tSix x.u x.v x.s x.t x.b₂ x.b₄ x.d₈ x.d₆ := by
  rw [eform]; simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,tSix,q]; norm_num

theorem eFive (x : BPoint) : x.e.coeff 5=x.d₅-x.b₁-x.w*x.s-x.b₄*x.t-x.v*x.q := by
  rw [eform]; simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num

theorem eThree (x : BPoint) : x.e.coeff 3=x.d₃-x.b₁*x.s-x.b₂*x.t-x.w*x.q := by
  rw [eform]; simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]; norm_num

end BPoint

private theorem peel_add_snd (fs : List ℝ[X]) (p q : ℝ[X]) :
    (peel fs (p+q)).2=(peel fs p).2+(peel fs q).2 := by
  induction fs generalizing p q with
  | nil => rfl
  | cons f fs ih =>
    simp only [peel,coeff_add,add_smul]
    rw [show p+q-(p.coeff f.natDegree • f+q.coeff f.natDegree • f) =
      (p-p.coeff f.natDegree • f)+(q-q.coeff f.natDegree • f) by abel,ih]

private theorem peel_sub_snd (fs : List ℝ[X]) (p q : ℝ[X]) :
    (peel fs (p-q)).2=(peel fs p).2-(peel fs q).2 := by
  have eq := peel_add_snd fs (p-q) q
  rw [sub_add_cancel] at eq
  rw [eq]; abel

private theorem peel_preserve (fs : List ℝ[X]) (p : ℝ[X]) (j N : ℕ) (bound : p.natDegree ≤ N)
    (protect : ∀ f ∈ fs, N < f.natDegree ∨ f.coeff j=0) : (peel fs p).2.coeff j=p.coeff j := by
  induction fs generalizing p with
  | nil => rfl
  | cons f fs ih =>
    have cond := protect _ (List.mem_cons_self ..)
    have next := fun g hg => protect g (List.mem_cons_of_mem f hg)
    by_cases hf : N < f.natDegree
    · simp only [peel,coeff_eq_zero_of_natDegree_lt (bound.trans_lt hf),zero_smul,sub_zero,ih p bound next]
    · have bnd : (p-p.coeff f.natDegree • f).natDegree ≤ N :=
        (natDegree_sub_le ..).trans (max_le bound ((natDegree_smul_le _ _).trans (le_of_not_gt hf)))
      simp only [peel,ih _ bnd next,coeff_sub,coeff_smul,cond.resolve_left hf,smul_zero,sub_zero]

private def pivDegrees : List ℕ := [28,24,22,21,20,16,14,13,12,8,4,2,1,0]

private theorem basis_degree_list (x : BPoint) (P : ℕ → Prop) :
    (∀ f ∈ bBasis x.c x.d, P f.natDegree) ↔ ∀ i ∈ pivDegrees, P i := by
  obtain ⟨ch,dh⟩ := x.topPair
  norm_num [bBasis,pivDegrees,List.forall_mem_cons,natDegree_mul,ch.monic.ne_zero,dh.monic.ne_zero,ch.deg,dh.deg]

private theorem fixed_rem (x y : BPoint) (p : ℝ[X]) : (peel (bBasis y.c y.d) (x.rem p)).2=x.rem p := by
  have ch := x.topPair.1
  have dh := x.topPair.2
  have piv := peel_pivots _ (p-x.c*x.d^2) (bBasis_echelon _ _ ch.monic dh.monic ch.deg dh.deg)
  have hx := (basis_degree_list x (fun j => (x.rem p).coeff j=0)).mp piv
  have hy := (basis_degree_list y (fun j => (x.rem p).coeff j=0)).mpr hx
  have zeroList (fs : List ℝ[X]) (f : ℝ[X]) (hz : ∀ g ∈ fs, f.coeff g.natDegree=0) :
      (peel fs f).2=f := by
    induction fs with
    | nil => rfl
    | cons g fs ih => simp only [peel,hz g (by simp),zero_smul,sub_zero,ih (fun v hv => hz v (by simp [hv]))]
  exact zeroList _ _ hy

private theorem zero_readout (x : BPoint) {U V R : ℝ[X]}
    (hU : U ∈ W5 x.c) (hV : V ∈ W5 x.c) (hR : R ∈ W5 x.c) :
    (peel (bBasis x.c x.d) (x.d*(x.c*U+V)+R)).2=0 := by
  obtain ⟨w,hw,eq⟩ := fourteen hU hV hR (d:=x.d) (by rfl)
  have e : x.d*(x.c*U+V)+R=linearPart (bBasis x.c x.d) w := by linear_combination eq
  have ⟨c,d⟩ := x.topPair
  exact (peel_zero_iff _ _ (bBasis_echelon _ _ c.monic d.monic c.deg d.deg)).mpr ⟨w,hw,e⟩

/-- Extract the original highest pivot and three low-degree linear forms.
The residual may be arbitrary; this is an exact decomposition for every target. -/
private theorem decompose (x : BPoint) (p : ℝ[X]) :
    ∃ h₀ h₁ h₂ h₄ v₀ v₁ v₂ v₄ : ℝ, ∃ R ∈ W5 x.c,
    p=x.c*x.d^2 + x.d*(C (x.coeffA p)*x.c^2+x.c*low h₀ h₁ h₂ h₄+low v₀ v₁ v₂ v₄)+R+x.rem p := by
  let fs := bBasis x.c x.d
  let z := peel fs (p-x.c*x.d^2)
  let ws := z.1
  have hz : ws.length=14 := peel_length ..
  have id := peel_identity fs (p-x.c*x.d^2)
  change p-x.c*x.d^2 = linearPart fs ws + x.rem p at id
  have ha : ws.head? = some (x.coeffA p) := by
    obtain ⟨ch,dh⟩ := x.topPair
    simp [ws,z,fs,bBasis,peel, BPoint.coeffA, natDegree_mul,ch.monic.ne_zero,dh.monic.ne_zero,ch.deg,dh.deg]
  clear_value ws
  rcases ws with _ | ⟨a,ws⟩ <;> simp at hz
  simp at ha; subst a
  rcases ws with _ | ⟨h₄,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨h₂,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨h₁,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨h₀,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨v₄,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨v₂,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨v₁,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨v₀,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨rc,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨r₄,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨r₂,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨r₁,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨r₀,ws⟩ <;> simp at hz
  subst ws
  have ⟨one,xx,x2,x4,hc⟩ := inW5 x.c
  refine ⟨h₀,h₁,h₂,h₄,v₀,v₁,v₂,v₄,C rc*x.c+low r₀ r₁ r₂ r₄,
    (W5 x.c).add_mem (scaled _ hc) (lowMem one xx x2 x4 r₀ r₁ r₂ r₄),?_⟩
  simp only [fs,bBasis,linearPart,smul_eq_C_mul] at id
  simp only [low]; linear_combination id

private theorem member5 {c g r : ℝ[X]} (hc : c ∈ W5 g) (hr : r ∈ W5 c) : r ∈ W5 g := by
  obtain ⟨a,b,e,f,k,rfl⟩ := repr5 hr
  have ⟨one,xx,x2,x4,_⟩ := inW5 g
  exact (W5 g).add_mem (lowMem one xx x2 x4 a b e f) (scaled _ hc)

private theorem change_middle (x y : BPoint) (p U : ℝ[X]) (b : ℝ)
    (cy : y.c=x.c+C b) (dy : y.d=x.d+U) (hU : U ∈ W5 y.c) (du : U.natDegree ≤ 2) :
    ∃ L : ℝ[X], L.natDegree≤14 ∧ y.rem p = x.rem p -
      (peel (bBasis y.c y.d) (C b*x.d*x.e+C (x.coeffA p)*U*x.c^2+L)).2 := by
  obtain ⟨h₀,h₁,h₂,h₄,v₀,v₁,v₂,v₄,R,hR,rep⟩ := decompose x p
  let H := low h₀ h₁ h₂ h₄
  let V := low v₀ v₁ v₂ v₄
  let G := C (x.coeffA p)*x.c+H-C b*x.quartic
  let L := U*(x.c*H+V-C b*x.c*x.quartic)-y.c*U^2
  have ⟨one,xx,x2,x4,cg⟩ := inW5 y.c
  have xc : x.c ∈ W5 y.c := by rw [show x.c=y.c-C b by rw [cy]; abel]; exact (W5 _).sub_mem cg (scalarMem _ one)
  have xq : x.quartic ∈ W5 y.c := by
    unfold BPoint.quartic
    exact (W5 _).add_mem ((W5 _).add_mem ((W5 _).add_mem x4 (scaled _ x2)) (scaled _ xx)) (scalarMem _ one)
  have hg : G ∈ W5 y.c := (W5 _).sub_mem ((W5 _).add_mem (scaled _ xc) (lowMem one xx x2 x4 h₀ h₁ h₂ h₄)) (scaled _ xq)
  have hu' : G-C 2*U ∈ W5 y.c := (W5 _).sub_mem hg (scaled 2 hU)
  have hv' : V-C b*G ∈ W5 y.c := (W5 _).sub_mem (lowMem one xx x2 x4 v₀ v₁ v₂ v₄) (scaled _ hg)
  have hid : p-y.c*y.d^2 =
      (y.d*(y.c*(G-C 2*U)+(V-C b*G))+R)+x.rem p-
      (C b*x.d*x.e+C (x.coeffA p)*U*x.c^2+L) := by
    change p=x.c*x.d^2+x.d*(C (x.coeffA p)*x.c^2+x.c*H+V)+R+x.rem p at rep
    conv_lhs => rw [rep]
    simp only [L,G,BPoint.e,cy,dy,map_ofNat]; ring
  have dc := x.topPair.1.deg
  have dc' := y.topPair.1.deg
  have vdeg : V.natDegree≤4 := by dsimp [V,low]; compute_degree!
  have hdeg : H.natDegree≤4 := by dsimp [H,low]; compute_degree!
  have qdeg : x.quartic.natDegree≤4 := by unfold BPoint.quartic; compute_degree!
  refine ⟨L,?_,?_⟩
  · dsimp only [L]; compute_degree <;> omega
  · unfold BPoint.rem
    rw [hid,peel_sub_snd,peel_add_snd,zero_readout y hu' hv' (member5 xc hR),zero_add,fixed_rem]; rfl

private theorem convolution_tables (x : BPoint) :
    (x.d*x.e).coeff 18=x.e.coeff 6 ∧ (x.d*x.e).coeff 17=x.e.coeff 5 ∧
    (x.d*x.e).coeff 15=x.e.coeff 3+(x.u+x.s)*x.e.coeff 5+(x.v+x.t)*x.e.coeff 6 ∧
    (x.c^2).coeff 16=1 ∧ (x.c^2).coeff 15=0 ∧ (x.c^2).coeff 14=2*x.u ∧ (x.c^2).coeff 13=2*x.v := by
  obtain ⟨d12,d11,d10,d9⟩ := x.dtable
  obtain ⟨c8,c7,c6,c5⟩ := x.ctable
  have dz (i : ℕ) (hi : 12 < i) : x.d.coeff i=0 := coeff_eq_zero_of_natDegree_lt (x.topPair.2.deg.trans_lt hi)
  have cz (i : ℕ) (hi : 8 < i) : x.c.coeff i=0 := coeff_eq_zero_of_natDegree_lt (x.topPair.1.deg.trans_lt hi)
  have ez (i : ℕ) (hi : 6 < i) : x.e.coeff i=0 := coeff_eq_zero_of_natDegree_lt (x.eDegree.trans_lt hi)
  norm_num [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
    d12,d11,d10,d9,c8,c7,c6,c5,dz,cz,ez] <;> ring <;> simp

/-- With input degree at most 18, only the degree-16 pivot can affect a lower
row among 15,17,18. Its predecessor coefficient vanishes by centering. -/
private theorem middle_unchanged (x : BPoint) (P : ℝ[X]) (deg : P.natDegree≤18)
    (j : ℕ) (hj : j=15 ∨ j=17 ∨ j=18) :
    (peel (bBasis x.c x.d) P).2.coeff j=P.coeff j := by
  obtain ⟨c,d⟩ := x.topPair
  apply peel_preserve _ _ _ _ deg
  have d11 := x.dtable.2.1
  rcases hj with rfl|rfl|rfl <;> simp only [bBasis,List.forall_mem_cons]
  all_goals repeat' apply And.intro
  all_goals first
    | (solve | left; norm_num [natDegree_mul,c.monic.ne_zero,d.monic.ne_zero,c.deg,d.deg])
    | (solve | right; apply coeff_eq_zero_of_natDegree_lt; norm_num [natDegree_mul,c.monic.ne_zero,d.monic.ne_zero,c.deg,d.deg])
    | right; simpa only [show (15:ℕ)=11+4 by decide,coeff_mul_X_pow] using d11
    | simp

private theorem bounded_high (x : BPoint) (P : ℝ[X]) (N : ℕ) (hp : P.natDegree≤N) (i : ℕ) (hi : N < i) :
    (peel (bBasis x.c x.d) P).2.coeff i=0 := by
  rw [peel_preserve _ _ _ N hp (fun f _ => by
    by_cases h : N < f.natDegree
    · exact Or.inl h
    · exact Or.inr (coeff_eq_zero_of_natDegree_lt ((le_of_not_gt h).trans_lt hi)))]
  exact coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi)

def BPoint.middle (x : BPoint) (b e₂ e₁ : ℝ) : BPoint :=
  {x with b₀:=x.b₀+b,d₂:=x.d₂+e₂,d₁:=x.d₁+e₁}

theorem middle_rows (x : BPoint) (p : ℝ[X]) (b e₂ e₁ : ℝ) :
    let y := x.middle b e₂ e₁
    let a := x.coeffA p
    let t₆ := x.e.coeff 6
    let t₅ := x.e.coeff 5
    let t₃ := x.e.coeff 3
    (∀ j : ℕ, 18 < j → (y.rem p).coeff j=(x.rem p).coeff j) ∧
    (y.rem p).coeff 18=(x.rem p).coeff 18-(t₆*b+a*e₂) ∧
    (y.rem p).coeff 17=(x.rem p).coeff 17-(t₅*b+a*e₁) ∧
    (y.rem p).coeff 15=(x.rem p).coeff 15-
      ((t₃+(x.u+x.s)*t₅+(x.v+x.t)*t₆)*b+2*a*(x.v*e₂+x.u*e₁)) := by
  let y := x.middle b e₂ e₁
  let U : ℝ[X] := C e₂*X^2+C e₁*X
  have cy : y.c=x.c+C b := by dsimp only [y,BPoint.middle,BPoint.c,low]; rw [map_add]; abel
  have dy : y.d=x.d+U := by dsimp only [y,BPoint.middle,BPoint.d,twelve,low,U]; simp only [map_add]; ring
  have du : U.natDegree≤2 := by dsimp [U]; compute_degree!
  obtain ⟨one,xx,x2,_,_⟩ := inW5 y.c
  have um : U ∈ W5 y.c := (W5 _).add_mem (scaled _ x2) (scaled _ xx)
  obtain ⟨L,hl,rep⟩ := change_middle x y p U b cy dy um du
  let T := C b*x.d*x.e+C (x.coeffA p)*U*x.c^2
  have ddeg := x.topPair.2.deg
  have cdeg := x.topPair.1.deg
  have edeg := x.eDegree
  have cap : T.natDegree≤18 := by dsimp only [T]; compute_degree <;> omega
  have cap' : (T+L).natDegree≤18 := (natDegree_add_le ..).trans (max_le cap (by omega))
  change y.rem p=x.rem p-(peel (bBasis y.c y.d) (T+L)).2 at rep
  have mid (j : ℕ) (hj : j=15 ∨ j=17 ∨ j=18) :
      (y.rem p).coeff j=(x.rem p).coeff j-T.coeff j := by
    rw [rep,coeff_sub,middle_unchanged y _ cap' j hj,coeff_add,
      coeff_eq_zero_of_natDegree_lt (hl.trans_lt (by rcases hj with rfl|rfl|rfl <;> decide)),add_zero]
  obtain ⟨v18,v17,v15,c16,c15,c14,c13⟩ := convolution_tables x
  have M : T = C b*(x.d*x.e)+C (x.coeffA p)*(C e₂*(x.c^2*X^2)+C e₁*(x.c^2*X)) := by
    dsimp only [T,U]; ring
  dsimp only
  change (∀ j : ℕ, 18 < j → (y.rem p).coeff j=(x.rem p).coeff j) ∧ _
  refine ⟨fun j h => by rw [rep,coeff_sub,bounded_high y _ 18 cap' j h,sub_zero],?_,?_,?_⟩
  all_goals change (y.rem p).coeff _ = _
  · rw [mid 18 (by simp),M]
    norm_num [coeff_add,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X,v18,c16,
      coeff_eq_zero_of_natDegree_lt (show (x.c^2).natDegree<17 by rw [natDegree_pow,cdeg]; decide)] <;> ring
  · rw [mid 17 (by simp),M]
    norm_num [coeff_add,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X,v17,c16,c15] <;> ring
  · rw [mid 15 (by simp),M]
    norm_num [coeff_add,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X,v15,c14,c13] <;> ring

/-! ### Changing the degree-twelve constant -/

private def divSquare (x : BPoint) : ℝ[X] :=
  low (2*x.b₄+x.u^2-x.d₈-(x.u-x.s)*(x.u+x.s)) (x.v-x.t) (x.u-x.s) 1

/-- After monic division of C² by D, its eleventh coefficient is Δ. -/
private theorem square_residue (x : BPoint) :
    (x.c^2-x.d*divSquare x).natDegree≤11 ∧
    (x.c^2-x.d*divSquare x).coeff 11=x.delta := by
  have dc := x.topPair.1.deg
  have dd := x.topPair.2.deg
  obtain ⟨d12,d11,d10,d9⟩ := x.dtable
  obtain ⟨c8,c7,c6,c5⟩ := x.ctable
  obtain ⟨_,_,_,c16,c15,c14,c13⟩ := convolution_tables x
  have cz (i : ℕ) (hi : 8 < i) : x.c.coeff i=0 := coeff_eq_zero_of_natDegree_lt (dc.trans_lt hi)
  have dz (i : ℕ) (hi : 12 < i) : x.d.coeff i=0 := coeff_eq_zero_of_natDegree_lt (dd.trans_lt hi)
  have c4 : x.c.coeff 4=x.b₄ := by simp only [BPoint.c,oct,low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have c3 : x.c.coeff 3=x.w := by simp only [BPoint.c,oct,low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have d8 : x.d.coeff 8=x.d₈ := by simp only [BPoint.d,twelve,low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have d7 : x.d.coeff 7=x.w+x.u*x.t+x.v*x.s := by simp only [BPoint.d,twelve,low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have pair : (x.c^2).coeff 12=2*x.b₄+x.u^2 ∧ (x.c^2).coeff 11=2*x.w+2*x.u*x.v := by
    norm_num [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,cz,c8,c7,c6,c5,c4,c3] <;> ring <;> simp
  have J : x.d*divSquare x = C (2*x.b₄+x.u^2-x.d₈-(x.u-x.s)*(x.u+x.s))*x.d +
      C (x.v-x.t)*(x.d*X)+C (x.u-x.s)*(x.d*X^2)+x.d*X^4 := by
    simp only [divSquare,low,map_one]; ring
  have cap : (x.c^2-x.d*divSquare x).natDegree≤16 := by
    have jj : (divSquare x).natDegree≤4 := by unfold divSquare low; compute_degree!
    compute_degree <;> omega
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases h : 16 < i
    · exact coeff_eq_zero_of_natDegree_lt (cap.trans_lt h)
    · have le : i≤16 := le_of_not_gt h
      interval_cases i <;> rw [J] <;> simp only [coeff_sub,coeff_add,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X] <;>
        norm_num [coeff_sub,coeff_add,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X,
          c16,c15,c14,c13,pair.1,dz,d12,d11,d10,d9,d8] <;> ring
  · rw [J]
    simp only [coeff_sub,coeff_add,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X]
    norm_num [coeff_sub,coeff_add,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X,pair.2,d11,d10,d9,d7,BPoint.delta,prefixDelta]
    ring

private theorem quartic_residue (x : BPoint) (a b c e : ℝ) :
    (x.c*low a b c e-C e*x.d).natDegree≤10 := by
  have dc := x.topPair.1.deg
  have dd := x.topPair.2.deg
  have q : (low a b c e).natDegree≤4 := by unfold low; compute_degree!
  have bound : (x.c*low a b c e-C e*x.d).natDegree≤12 := by compute_degree <;> omega
  have exp : x.c*low a b c e = C a*x.c+C b*(x.c*X)+C c*(x.c*X^2)+C e*(x.c*X^4) := by
    unfold low; ring
  have cz (i : ℕ) (hi : 8 < i) : x.c.coeff i=0 := coeff_eq_zero_of_natDegree_lt (dc.trans_lt hi)
  obtain ⟨c8,c7,_,_⟩ := x.ctable
  obtain ⟨d12,d11,_,_⟩ := x.dtable
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases h : 12 < i
  · exact coeff_eq_zero_of_natDegree_lt (bound.trans_lt h)
  · have j : i≤12 := le_of_not_gt h
    interval_cases i <;> rw [exp] <;> norm_num [coeff_sub,coeff_add,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X,cz,c8,c7,d12,d11]

def BPoint.shiftConstant (x : BPoint) (h : ℝ) : BPoint := {x with d₀:=x.d₀+h}

theorem constant_rows (x : BPoint) (p : ℝ[X]) (h : ℝ) :
    let y := x.shiftConstant h
    (∀ j : ℕ, 11 < j → (y.rem p).coeff j=(x.rem p).coeff j) ∧
    (y.rem p).coeff 11=(x.rem p).coeff 11-x.coeffA p*x.delta*h := by
  let y := x.shiftConstant h
  have cy : y.c=x.c := rfl
  have dy : y.d=x.d+C h := by dsimp only [y,BPoint.shiftConstant,BPoint.d,twelve,low]; simp only [map_add]; abel
  obtain ⟨h₀,h₁,h₂,h₄,v₀,v₁,v₂,v₄,R,hR,rep⟩ := decompose x p
  let H := low h₀ h₁ h₂ h₄
  let V := low v₀ v₁ v₂ v₄
  let a := x.coeffA p
  let J := divSquare y
  let K := y.c^2-y.d*J
  let L := C h*(y.c*H-C h₄*y.d + V) - y.c*(C h)^2
  have ⟨one,xx,x2,x4,cg⟩ := inW5 y.c
  have jm : J ∈ W5 y.c := lowMem one xx x2 x4 _ _ _ _
  have hu : C a*y.c+H-C (2*h) ∈ W5 y.c := (W5 _).sub_mem ((W5 _).add_mem (scaled _ cg)
    (lowMem one xx x2 x4 h₀ h₁ h₂ h₄)) (scalarMem _ one)
  have hv : V-C (a*h)*J-C (h*h₄) ∈ W5 y.c := (W5 _).sub_mem ((W5 _).sub_mem
    (lowMem one xx x2 x4 v₀ v₁ v₂ v₄) (scaled _ jm)) (scalarMem _ one)
  let S := y.d*(y.c*(C a*y.c+H-C (2*h))+(V-C (a*h)*J-C (h*h₄)))+R
  have hid : p-y.c*y.d^2 = S+x.rem p-(C (a*h)*K+L) := by
    change p=x.c*x.d^2+x.d*(C a*x.c^2+x.c*H+V)+R+x.rem p at rep
    conv_lhs => rw [rep]
    simp only [S,K,L,cy,dy,map_mul,map_ofNat]; ring
  have eq : y.rem p=x.rem p-(peel (bBasis y.c y.d) (C (a*h)*K+L)).2 := by
    unfold BPoint.rem
    rw [hid,peel_sub_snd,peel_add_snd,zero_readout y hu hv hR,zero_add,fixed_rem]; rfl
  have kbound : K.natDegree≤11 := (square_residue y).1
  have tbound : (y.c*H-C h₄*y.d).natDegree≤10 := quartic_residue y h₀ h₁ h₂ h₄
  have vbound : V.natDegree≤4 := by dsimp only [V,low]; compute_degree!
  have dc := y.topPair.1.deg
  have lbound : L.natDegree≤10 := by
    have cap := (natDegree_add_le (y.c*H-C h₄*y.d) V).trans (max_le tbound (vbound.trans (by decide : 4≤10)))
    exact (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le _ _).trans cap)
      (by compute_degree <;> omega))
  have total : (C (a*h)*K+L).natDegree≤11 := (natDegree_add_le ..).trans
    (max_le ((natDegree_C_mul_le _ _).trans kbound) (lbound.trans (by decide)))
  dsimp only
  change (∀ j : ℕ, 11 < j → (y.rem p).coeff j=(x.rem p).coeff j) ∧ _
  refine ⟨fun j hi => by rw [eq,coeff_sub,bounded_high y _ 11 total j hi,sub_zero],?_⟩
  have fix : ∀ f ∈ bBasis y.c y.d, 11 < f.natDegree ∨ f.coeff 11=0 := by
    have degrees := (basis_degree_list y (fun j=>11 < j ∨ j < 11)).mpr (by decide)
    intro f hf; rcases degrees f hf with gt|lt
    · exact Or.inl gt
    · exact Or.inr (coeff_eq_zero_of_natDegree_lt lt)
  change (y.rem p).coeff 11=_
  rw [eq,coeff_sub,peel_preserve _ _ 11 11 total fix,coeff_add,
    coeff_eq_zero_of_natDegree_lt (lbound.trans_lt (by decide : 10<11)),add_zero,coeff_C_mul]
  change _ - a*h*K.coeff 11 = _
  rw [show K.coeff 11=y.delta from (square_residue y).2]
  change _-a*h*x.delta = _-a*x.delta*h
  ring

/-! ### Recovery of the six upper rows -/

theorem upper_heads (x : BPoint) (p : ℝ[X]) :
    (x.rem p).coeff 30=p.coeff 30-(3*x.u+2*x.s) ∧
    (x.rem p).coeff 29=p.coeff 29-(3*x.v+2*x.t) ∧
    (x.rem p).coeff 27=p.coeff 27-(3*x.w+4*(x.u*(x.v+x.t)+x.v*(x.u+x.s))-4*x.u*x.v+2*(x.u+x.s)*(x.v+x.t)) := by
  obtain ⟨ch,dh⟩ := x.topPair
  obtain ⟨c8,c7,c6,c5⟩ := x.ctable
  obtain ⟨d12,d11,d10,d9⟩ := x.dtable
  have d7 : x.d.coeff 7=x.w+x.u*x.t+x.v*x.s := by simp only [BPoint.d,twelve,low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have c3 : x.c.coeff 3=x.w := by simp only [BPoint.c,oct,low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have cz (i : ℕ) (hi : 8 < i) : x.c.coeff i=0 := coeff_eq_zero_of_natDegree_lt (ch.deg.trans_lt hi)
  have dz (i : ℕ) (hi : 12 < i) : x.d.coeff i=0 := coeff_eq_zero_of_natDegree_lt (dh.deg.trans_lt hi)
  have d2z (i : ℕ) (hi : 24 < i) : (x.d^2).coeff i=0 := coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow,dh.deg]; omega)
  have values : (x.d^2).coeff 24=1 ∧ (x.d^2).coeff 23=0 ∧ (x.d^2).coeff 22=2*(x.u+x.s) ∧
      (x.d^2).coeff 21=2*(x.v+x.t) ∧ (x.d^2).coeff 19=2*(x.w+x.u*x.t+x.v*x.s)+2*(x.u+x.s)*(x.v+x.t) := by
    norm_num [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
      dz,d12,d11,d10,d9,d7] <;> ring <;> simp
  obtain ⟨dc24,dc23,dc22,dc21,dc19⟩ := values
  have main (j : ℕ) (hj : j=27 ∨ j=29 ∨ j=30) : (x.rem p).coeff j=p.coeff j-(x.c*x.d^2).coeff j := by
    have tot := dh.mul (ch.mul ch)
    have hnext : (x.d*(x.c*x.c)).coeff 27=0 := by
      have eq := tot.next
      rw [nextCoeff_of_natDegree_pos (by have := tot.deg; omega),tot.deg] at eq
      simpa using eq
    unfold BPoint.rem
    rw [peel_preserve _ _ _ _ le_rfl _,coeff_sub]
    intro f hf; right
    have mem : ∀ f ∈ bBasis x.c x.d, f.coeff j=0 := by
      rcases hj with rfl|rfl|rfl <;> simp only [bBasis,List.forall_mem_cons]
      all_goals repeat' apply And.intro
      all_goals first | exact hnext | (solve | apply coeff_eq_zero_of_natDegree_lt; norm_num [natDegree_mul,ch.monic.ne_zero,dh.monic.ne_zero,ch.deg,dh.deg]) | simp
    exact mem _ hf
  rw [main 30 (by simp),main 29 (by simp),main 27 (by simp)]
  rw [show (x.c*x.d^2).coeff 30 = 3*x.u+2*x.s by
        rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        norm_num [Finset.sum_range_succ,cz,d2z,c8,c7,c6,dc24,dc23,dc22]; ring,
      show (x.c*x.d^2).coeff 29 = 3*x.v+2*x.t by
        rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        norm_num [Finset.sum_range_succ,cz,d2z,c8,c7,c6,c5,dc24,dc23,dc22,dc21]; ring]
  simp only [true_and,sub_right_inj]
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,cz,d2z,c8,c7,c6,c5,c3,dc24,dc23,dc22,dc21,dc19]; ring

/-- Increment d6, d5, or d3 by z. Its highest changed nonpivot row has
coefficient shift 2z; all rows above it stay fixed. -/
private theorem upper_step (x y : BPoint) (p : ℝ[X]) (k : ℕ) (hk : k=6 ∨ k=5 ∨ k=3) (z : ℝ)
    (cy : y.c=x.c) (dy : y.d=x.d+C z*X^k) :
    (∀ j : ℕ, 20+k < j → (y.rem p).coeff j=(x.rem p).coeff j) ∧
    (y.rem p).coeff (20+k)=(x.rem p).coeff (20+k)-2*z := by
  obtain ⟨h₀,h₁,h₂,h₄,v₀,v₁,v₂,v₄,R,hR,rep⟩ := decompose x p
  let a := x.coeffA p
  let H := low h₀ h₁ h₂ h₄
  let V := low v₀ v₁ v₂ v₄
  let F := C a*x.c^2 + x.c*H + V
  let U : ℝ[X] := C z*X^k
  let L := x.c*U^2+U*F
  let M := C (2*z)*((x.c*x.d)*X^k)+L
  have ⟨one,xx,x2,x4,cg⟩ := inW5 y.c
  rw [← cy] at hR
  have hu : C a*y.c+H ∈ W5 y.c := (W5 _).add_mem (scaled _ cg) (lowMem one xx x2 x4 h₀ h₁ h₂ h₄)
  have hv : V ∈ W5 y.c := lowMem one xx x2 x4 v₀ v₁ v₂ v₄
  have eq : y.rem p=x.rem p-(peel (bBasis y.c y.d) M).2 := by
    have hid : p-y.c*y.d^2 = (y.d*(y.c*(C a*y.c+H)+V)+R)+x.rem p-M := by
      change p=x.c*x.d^2+x.d*F+R+x.rem p at rep
      conv_lhs => rw [rep]
      simp only [M,L,U,F,cy,dy,map_mul,map_ofNat]; ring
    change (peel (bBasis y.c y.d) (p-y.c*y.d^2)).2=_
    rw [hid,peel_sub_snd,peel_add_snd,zero_readout y hu hv hR,zero_add,fixed_rem]
  obtain ⟨ch,dh⟩ := x.topPair
  have dc := ch.deg
  have dd := dh.deg
  have dF : F.natDegree≤16 := by
    have hh : H.natDegree≤4 := by dsimp only [H,low]; compute_degree!
    have vv : V.natDegree≤4 := by dsimp only [V,low]; compute_degree!
    dsimp only [F]; compute_degree <;> omega
  have dU : U.natDegree≤k := (natDegree_C_mul_le ..).trans (by simp)
  have dL : L.natDegree<20+k := by
    dsimp only [L]; compute_degree <;> rcases hk with rfl|rfl|rfl <;> omega
  have dM : M.natDegree≤20+k := by
    dsimp only [M]; compute_degree <;> omega
  have lead : (x.c*x.d).coeff 20=1 := by
    have top := ch.mul dh
    rw [← show (x.c*x.d).natDegree=20 from top.deg,coeff_natDegree,top.monic.leadingCoeff]
  have prevent := (basis_degree_list y (fun i=>20+k < i ∨ i < 20+k)).mpr (by rcases hk with rfl|rfl|rfl <;> decide)
  refine ⟨fun j hi => by rw [eq,coeff_sub,bounded_high y _ _ dM j hi,sub_zero],?_⟩
  rw [eq,coeff_sub,peel_preserve _ _ _ _ dM (fun f hf => (prevent f hf).imp id coeff_eq_zero_of_natDegree_lt)]
  dsimp only [M]
  rw [coeff_add,coeff_C_mul,coeff_mul_X_pow,coeff_eq_zero_of_natDegree_lt dL,lead,mul_one,add_zero]

/-! ### The six-coordinate real inverse -/

structure SixCoordinates where
  u : ℝ
  v : ℝ
  b₄ : ℝ
  b₂ : ℝ
  d₈ : ℝ
  d₄ : ℝ

def BPoint.free (x : BPoint) : SixCoordinates := ⟨x.u,x.v,x.b₄,x.b₂,x.d₈,x.d₄⟩

def startPoint (p : ℝ[X]) (f : SixCoordinates) : BPoint :=
  let d10 := (p.coeff 30-f.u)/2
  let d9 := (p.coeff 29-f.v)/2
  let w := (p.coeff 27-4*(f.u*d9+f.v*d10)+4*f.u*f.v-2*d10*d9)/3
  ⟨f.u,f.v,w,d10-f.u,d9-f.v,0,0,f.b₂,f.b₄,f.d₈,0,0,f.d₄,0,0,0,0⟩

def BPoint.add6 (x : BPoint) (z : ℝ) := {x with d₆:=x.d₆+z}
def BPoint.add5 (x : BPoint) (z : ℝ) := {x with d₅:=x.d₅+z}
def BPoint.add3 (x : BPoint) (z : ℝ) := {x with d₃:=x.d₃+z}
def BPoint.addC1 (x : BPoint) (z : ℝ) :=
  {x with b₁:=x.b₁+z,d₅:=x.d₅-z/2,d₃:=x.d₃-x.s*z/2}

def StepAt (x y : BPoint) (p : ℝ[X]) (n : ℕ) (response : ℝ) : Prop :=
  (∀ j : ℕ, n < j → (y.rem p).coeff j=(x.rem p).coeff j) ∧
    (y.rem p).coeff n=(x.rem p).coeff n-response

theorem step6 (x : BPoint) (p : ℝ[X]) (z : ℝ) : StepAt x (x.add6 z) p 26 (2*z) := by
  apply upper_step x (x.add6 z) p 6 (Or.inl rfl) z rfl
  simp only [BPoint.d,BPoint.add6,twelve,map_add]; ring

theorem step5 (x : BPoint) (p : ℝ[X]) (z : ℝ) : StepAt x (x.add5 z) p 25 (2*z) := by
  apply upper_step x (x.add5 z) p 5 (Or.inr (Or.inl rfl)) z rfl
  simp only [BPoint.d,BPoint.add5,twelve,map_add]; ring

theorem step3 (x : BPoint) (p : ℝ[X]) (z : ℝ) : StepAt x (x.add3 z) p 23 (2*z) := by
  apply upper_step x (x.add3 z) p 3 (Or.inr (Or.inr rfl)) z rfl
  simp only [BPoint.d,BPoint.add3,twelve,map_add]; ring

theorem stepC (x : BPoint) (p : ℝ[X]) (z : ℝ) : StepAt x (x.addC1 z) p 19 (z*x.e.coeff 6) := by
  have shift := c1_shift p x.u x.v x.w x.s x.t x.b₀ x.b₁ x.b₂ x.b₄ x.d₈ x.d₆ x.d₅ x.d₄ x.d₃ x.d₂ x.d₁ x.d₀ z
  constructor
  · intro j hj; simpa only [if_neg (by omega : j≠19),sub_zero] using shift j hj.le
  · rw [x.eSix]; exact (by simpa only [if_true] using shift 19 le_rfl)

def solveUpper (p : ℝ[X]) (f : SixCoordinates) : BPoint :=
  let x := startPoint p f
  let y := x.add6 ((x.rem p).coeff 26/2)
  let z := y.add5 ((y.rem p).coeff 25/2)
  z.add3 ((z.rem p).coeff 23/2)

def solve19 (p : ℝ[X]) (x : BPoint) : BPoint := x.addC1 ((x.rem p).coeff 19/x.e.coeff 6)

def solveMiddle (p : ℝ[X]) (x : BPoint) : BPoint :=
  let r := x.rem p
  let b := (r.coeff 15-2*x.v*r.coeff 18-2*x.u*r.coeff 17)/x.lambda
  x.middle b ((r.coeff 18-x.e.coeff 6*b)/x.coeffA p) ((r.coeff 17-x.e.coeff 5*b)/x.coeffA p)

def solve11 (p : ℝ[X]) (x : BPoint) : BPoint :=
  x.shiftConstant ((x.rem p).coeff 11/(x.coeffA p*x.delta))

def sixPoint (p : ℝ[X]) (f : SixCoordinates) : BPoint :=
  solve11 p (solveMiddle p (solve19 p (solveUpper p f)))

def sixRows : List ℕ := [10,9,7,6,5,3]

def StrongAt (x : BPoint) (p : ℝ[X]) : Prop :=
  x.delta≠0 ∧ x.e.coeff 6≠0 ∧ x.lambda≠0 ∧ x.coeffA p≠0

/-- All four guards used by the explicit inverse, along with the six final
coefficient equations. There are six real coordinates in f. -/
def SixAccepts (p : ℝ[X]) (f : SixCoordinates) : Prop :=
  let a := solveUpper p f
  let b := solve19 p a
  let c := solveMiddle p b
  a.e.coeff 6≠0 ∧ b.lambda≠0 ∧ b.coeffA p≠0 ∧ c.delta≠0 ∧ c.coeffA p≠0 ∧
    ∀ j ∈ sixRows, ((solve11 p c).rem p).coeff j=0

def Clear (x : BPoint) (p : ℝ[X]) (rows : List ℕ) : Prop := ∀ i ∈ rows, (x.rem p).coeff i=0

theorem StepAt.clear {x y : BPoint} {p : ℝ[X]} {n : ℕ} {z : ℝ} {rows : List ℕ}
    (step : StepAt x y p n z) (hi : ∀ i∈rows, n < i) :
    Clear y p rows ↔ Clear x p rows := by
  constructor <;> intro hz i mem
  · rw [← step.1 i (hi i mem)]; exact hz i mem
  · rw [step.1 i (hi i mem)]; exact hz i mem

theorem StepAt.insert {x y : BPoint} {p : ℝ[X]} {n : ℕ} {z : ℝ} {rows : List ℕ}
    (step : StepAt x y p n z) (hi : ∀ i∈rows, n < i)
    (hz : z=(x.rem p).coeff n) (h : Clear x p rows) : Clear y p (n::rows) := by
  intro i hi'
  rcases List.mem_cons.mp hi' with rfl|tail
  · rw [step.2,hz,sub_self]
  · exact (step.clear hi).mpr h i tail

theorem solveUpper_clear (p : ℝ[X]) (f : SixCoordinates) :
    Clear (solveUpper p f) p [23,25,26,27,29,30] := by
  let x := startPoint p f
  let y := x.add6 ((x.rem p).coeff 26/2)
  let z := y.add5 ((y.rem p).coeff 25/2)
  have base : Clear x p [27,29,30] := by
    obtain ⟨h30,h29,h27⟩ := upper_heads x p
    simp [Clear,List.forall_mem_cons,h27,h29,h30]
    dsimp [x,startPoint]; split_ands <;> ring
  have h6 : Clear y p [26,27,29,30] := (step6 x p _).insert (by decide) (by ring) base
  have h5 : Clear z p [25,26,27,29,30] := (step5 y p _).insert (by decide) (by ring) h6
  exact (step3 z p _).insert (by decide) (by ring) h5

theorem solve19_clear (p : ℝ[X]) (x : BPoint) (t : x.e.coeff 6≠0)
    (h : Clear x p [23,25,26,27,29,30]) :
    Clear (solve19 p x) p [19,23,25,26,27,29,30] :=
  (stepC x p _).insert (by decide) (div_mul_cancel₀ _ t) h

theorem lambda_formula (x : BPoint) :
    x.lambda=x.e.coeff 3+(x.u+x.s-2*x.u)*x.e.coeff 5+(x.v+x.t-2*x.v)*x.e.coeff 6 := by
  unfold BPoint.lambda; ring

theorem solveMiddle_clear (p : ℝ[X]) (x : BPoint) (hl : x.lambda≠0) (ha : x.coeffA p≠0)
    (h : Clear x p [19,23,25,26,27,29,30]) :
    Clear (solveMiddle p x) p [15,17,18,19,23,25,26,27,29,30] := by
  let r := x.rem p
  let b := (r.coeff 15-2*x.v*r.coeff 18-2*x.u*r.coeff 17)/x.lambda
  let e₂ := (r.coeff 18-x.e.coeff 6*b)/x.coeffA p
  let e₁ := (r.coeff 17-x.e.coeff 5*b)/x.coeffA p
  have ⟨hi,h18,h17,h15⟩ := middle_rows x p b e₂ e₁
  have ⟨a,b',c⟩ := (affine_rows_iff (x.coeffA p) (x.e.coeff 6) (x.e.coeff 5) (x.e.coeff 3)
    (x.u+x.s) (x.v+x.t) x.u x.v b e₂ e₁ (r.coeff 18) (r.coeff 17) (r.coeff 15) ha
    (lambda_formula x ▸ hl)).mpr ⟨by rw [← lambda_formula],rfl,rfl⟩
  change Clear (x.middle b e₂ e₁) p _
  intro i mem
  simp only [List.mem_cons] at mem
  rcases mem with rfl|rfl|rfl|tail
  · exact h15.trans (sub_eq_zero.mpr c)
  · exact h17.trans (sub_eq_zero.mpr b')
  · exact h18.trans (sub_eq_zero.mpr a)
  · rw [hi i (by rcases tail with rfl|rfl|rfl|rfl|rfl|rfl|rfl|hh <;> first | decide | contradiction)]
    exact h i (by simpa only [List.mem_cons] using tail)

theorem solve11_clear (p : ℝ[X]) (x : BPoint) (hd : x.delta≠0) (ha : x.coeffA p≠0)
    (h : Clear x p [15,17,18,19,23,25,26,27,29,30]) :
    Clear (solve11 p x) p [11,15,17,18,19,23,25,26,27,29,30] := by
  have ⟨hi,he⟩ := constant_rows x p ((x.rem p).coeff 11/(x.coeffA p*x.delta))
  apply (show StepAt x (solve11 p x) p 11 _ from ⟨hi,he⟩).insert (by decide) _ h
  exact mul_div_cancel₀ _ (mul_ne_zero ha hd)

theorem accepted_rem (p : ℝ[X]) (hp : p.natDegree≤32) (hm : p.coeff 32=1) (hc : p.coeff 31=0)
    (f : SixCoordinates) (h : SixAccepts p f) : (sixPoint p f).rem p=0 := by
  obtain ⟨ht,hl,ha,hd,ha',six⟩ := h
  have main := solve11_clear p _ hd ha' (solveMiddle_clear p _ hl ha (solve19_clear p _ ht (solveUpper_clear p f)))
  let x := sixPoint p f
  apply (zero_iff_seventeen p hp hm hc x.u x.v x.w x.s x.t x.b₀ x.b₁ x.b₂ x.b₄ x.d₈ x.d₆ x.d₅ x.d₄ x.d₃ x.d₂ x.d₁ x.d₀).mpr
  intro i mem
  change (x.rem p).coeff i=0
  change Clear x p [11,15,17,18,19,23,25,26,27,29,30] at main
  change Clear x p sixRows at six
  have cover : ∀ j ∈ solvedRows ++ sevenRows,
      j ∈ [11,15,17,18,19,23,25,26,27,29,30] ∨ j ∈ sixRows := by decide
  rcases cover i mem with yes|yes
  · exact main _ yes
  · exact six _ yes

/-! ### Reconstruction of every regular witness -/

@[ext] theorem BPoint.ext_all {x y : BPoint} (u:x.u=y.u) (v:x.v=y.v) (w:x.w=y.w)
    (s:x.s=y.s) (t:x.t=y.t) (b₀:x.b₀=y.b₀) (b₁:x.b₁=y.b₁) (b₂:x.b₂=y.b₂) (b₄:x.b₄=y.b₄)
    (d₈:x.d₈=y.d₈) (d₆:x.d₆=y.d₆) (d₅:x.d₅=y.d₅) (d₄:x.d₄=y.d₄) (d₃:x.d₃=y.d₃)
    (d₂:x.d₂=y.d₂) (d₁:x.d₁=y.d₁) (d₀:x.d₀=y.d₀) : x=y := by cases x; cases y; simp_all

theorem upper_rebuild (x : BPoint) (p : ℝ[X]) (b0:x.b₀=0) (b1:x.b₁=0)
    (d2:x.d₂=0) (d1:x.d₁=0) (d0:x.d₀=0) (h : Clear x p [23,25,26,27,29,30]) :
    solveUpper p x.free=x := by
  let a := {x with d₆:=0,d₅:=0,d₃:=0}
  let b := a.add6 x.d₆
  let c := b.add5 x.d₅
  have eq : c.add3 x.d₃=x := by apply BPoint.ext_all <;> simp [a,b,c,BPoint.add3,BPoint.add5,BPoint.add6]
  have hz (i) (hi : i ∈ [23,25,26,27,29,30]) := h i hi
  obtain ⟨h30,h29,h27⟩ := upper_heads x p
  have s : (p.coeff 30-x.u)/2-x.u=x.s := by linarith only [h30,hz 30 (by decide)]
  have t : (p.coeff 29-x.v)/2-x.v=x.t := by linarith only [h29,hz 29 (by decide)]
  have du : (p.coeff 30-x.u)/2=x.u+x.s := by linarith only [s]
  have dv : (p.coeff 29-x.v)/2=x.v+x.t := by linarith only [t]
  have w : (p.coeff 27-4*(x.u*(x.v+x.t)+x.v*(x.u+x.s))+4*x.u*x.v-2*(x.u+x.s)*(x.v+x.t))/3=x.w := by
    linarith only [h27,hz 27 (by decide)]
  have start : startPoint p x.free=a := by
    apply BPoint.ext_all <;> dsimp only [startPoint,BPoint.free,a] <;> first | assumption | (symm; assumption) | rfl | (rw [du,dv]; exact w)
  have ⟨higher3,h3⟩ := step3 c p x.d₃
  have ⟨higher5,h5⟩ := step5 b p x.d₅
  have ⟨_,h6⟩ := step6 a p x.d₆
  change (b.rem p).coeff 26=_ at h6
  change (c.rem p).coeff 25=_ at h5
  rw [eq,hz 23 (by decide)] at h3
  have z25 : (c.rem p).coeff 25=0 := by rw [← higher3 25 (by decide),eq,hz 25 (by decide)]
  have z26 : (b.rem p).coeff 26=0 := by rw [← higher5 26 (by decide),← higher3 26 (by decide),eq,hz 26 (by decide)]
  rw [z25] at h5; rw [z26] at h6
  dsimp only [solveUpper]
  rw [start,show (a.rem p).coeff 26/2=x.d₆ by linarith only [h6]]
  change (b.add5 ((b.rem p).coeff 25/2)).add3 _=_
  rw [show (b.rem p).coeff 25/2=x.d₅ by linarith only [h5]]
  change c.add3 ((c.rem p).coeff 23/2)=_
  rw [show (c.rem p).coeff 23/2=x.d₃ by linarith only [h3],eq]

theorem coeffA_low (x y : BPoint) (p U : ℝ[X]) (b : ℝ) (du : U.natDegree ≤ 2)
    (cy : y.c=x.c+C b) (dy : y.d=x.d+U) : y.coeffA p=x.coeffA p := by
  have dc := y.topPair.1.deg
  have dd := x.topPair.2.deg
  have id : y.c*y.d^2-x.c*x.d^2=C b*x.d^2+2*y.c*x.d*U+y.c*U^2 := by rw [cy,dy]; ring
  have bound : (y.c*y.d^2-x.c*x.d^2).natDegree<28 := by rw [id]; compute_degree <;> omega
  have top := coeff_eq_zero_of_natDegree_lt bound
  rw [coeff_sub,sub_eq_zero] at top
  simp only [BPoint.coeffA,coeff_sub,top]

theorem middle_invariants (x : BPoint) (p : ℝ[X]) (b e₂ e₁ : ℝ) :
    let y:=x.middle b e₂ e₁
    y.delta=x.delta ∧ y.e.coeff 6=x.e.coeff 6 ∧ y.lambda=x.lambda ∧ y.coeffA p=x.coeffA p := by
  let y:=x.middle b e₂ e₁
  refine ⟨rfl,?_,?_,?_⟩
  · rw [BPoint.eSix,BPoint.eSix]; rfl
  · simp only [BPoint.lambda,BPoint.eThree,BPoint.eFive,BPoint.eSix,BPoint.q,BPoint.middle]
  · apply coeffA_low x y p (C e₂*X^2+C e₁*X) b (by compute_degree!)
    · dsimp only [y,BPoint.middle,BPoint.c,low]; simp only [map_add]; abel
    · dsimp only [y,BPoint.middle,BPoint.d,twelve,low]; simp only [map_add]; ring

theorem constant_invariants (x : BPoint) (p : ℝ[X]) (h : ℝ) :
    let y:=x.shiftConstant h
    y.delta=x.delta ∧ y.e.coeff 6=x.e.coeff 6 ∧ y.lambda=x.lambda ∧ y.coeffA p=x.coeffA p := by
  let y:=x.shiftConstant h
  refine ⟨rfl,?_,?_,?_⟩
  · rw [BPoint.eSix,BPoint.eSix]; rfl
  · simp only [BPoint.lambda,BPoint.eThree,BPoint.eFive,BPoint.eSix,BPoint.q,BPoint.shiftConstant]
  · apply coeffA_low x y p (C h) 0 (by simp) (by simp [y,BPoint.shiftConstant,BPoint.c])
    dsimp only [y,BPoint.shiftConstant,BPoint.d,twelve,low]; simp only [map_add]; abel

theorem solveMiddle_inv (p : ℝ[X]) (x : BPoint) :
    let y:=solveMiddle p x
    y.delta=x.delta ∧ y.e.coeff 6=x.e.coeff 6 ∧ y.lambda=x.lambda ∧ y.coeffA p=x.coeffA p :=
  middle_invariants x p _ _ _

theorem solve11_inv (p : ℝ[X]) (x : BPoint) :
    let y:=solve11 p x
    y.delta=x.delta ∧ y.e.coeff 6=x.e.coeff 6 ∧ y.lambda=x.lambda ∧ y.coeffA p=x.coeffA p :=
  constant_invariants x p _

theorem accepted_strong (p : ℝ[X]) (f : SixCoordinates) (h : SixAccepts p f) :
    StrongAt (sixPoint p f) p := by
  let a := solveUpper p f
  let b := solve19 p a
  let c := solveMiddle p b
  obtain ⟨ht,hl,ha,hd,hc,_⟩ := h
  obtain ⟨zd,ze,zl,za⟩ := solve11_inv p c
  obtain ⟨_,ce,cl,_⟩ := solveMiddle_inv p b
  have be : b.e.coeff 6=a.e.coeff 6 := by first | rfl | (simp only [BPoint.eSix] <;> rfl)
  unfold StrongAt sixPoint
  change (solve11 p c).delta≠0 ∧ (solve11 p c).e.coeff 6≠0 ∧ (solve11 p c).lambda≠0 ∧ (solve11 p c).coeffA p≠0
  rw [zd,ze,zl,za,ce,cl,be]; exact ⟨hd,ht,hl,hc⟩

theorem recovers_witness (x : BPoint) (p : ℝ[X]) (strong : StrongAt x p) (hit : x.rem p=0) :
    SixAccepts p x.free ∧ sixPoint p x.free=x := by
  let b := {x with b₀:=0,d₂:=0,d₁:=0,d₀:=0}
  let a := {b with b₁:=0,d₅:=b.d₅+b.b₁/2,d₃:=b.d₃+b.s*b.b₁/2}
  let c := b.middle x.b₀ x.d₂ x.d₁
  have xb : a.addC1 x.b₁=b := by apply BPoint.ext_all <;> simp [a,b,BPoint.addC1] <;> ring
  have endEq : c.shiftConstant x.d₀=x := by apply BPoint.ext_all <;> simp [c,b,BPoint.middle,BPoint.shiftConstant]
  have ⟨xs,xt,xl,xa⟩ := strong
  have ⟨cd,ct,cl,ca⟩ := constant_invariants c p x.d₀
  rw [endEq] at cd ct cl ca
  have ⟨bd,bt,bl,ba⟩ := middle_invariants b p x.b₀ x.d₂ x.d₁
  change c.delta=b.delta at bd
  change c.e.coeff 6=b.e.coeff 6 at bt
  change c.lambda=b.lambda at bl
  change c.coeffA p=b.coeffA p at ba
  have at6 : a.e.coeff 6=b.e.coeff 6 := by first | rfl | (simp only [BPoint.eSix] <;> rfl)
  have ha : a.e.coeff 6≠0 := by rwa [at6,← bt,← ct]
  have hb : b.lambda≠0 := by rwa [← bl,← cl]
  have hw : b.coeffA p≠0 := by rwa [← ba,← ca]
  have hcd : c.delta≠0 := cd ▸ xs
  have hca : c.coeffA p≠0 := ca ▸ xa
  have ⟨above11,row11⟩ := constant_rows c p x.d₀
  rw [endEq,hit] at above11 row11
  have cz (i : ℕ) (hi : 11 < i) : (c.rem p).coeff i=0 := (above11 _ hi).symm.trans (coeff_zero _)
  have ⟨above18,r18,r17,r15⟩ := middle_rows b p x.b₀ x.d₂ x.d₁
  change ∀ j : ℕ, 18 < j → (c.rem p).coeff j=(b.rem p).coeff j at above18
  have bz (i : ℕ) (hi : 18 < i) : (b.rem p).coeff i=0 := (above18 _ hi).symm.trans (cz i (by omega))
  have ⟨above19,r19⟩ := stepC a p x.b₁
  rw [xb] at above19 r19
  have aclear : Clear a p [23,25,26,27,29,30] := by
    intro i hi
    have big : 19 < i := (show ∀ j∈[23,25,26,27,29,30], 19 < j by decide) i hi
    exact (above19 _ big).symm.trans (bz _ (by omega))
  have upper : solveUpper p x.free=a := upper_rebuild a p rfl rfl rfl rfl rfl aclear
  have seed : solve19 p a=b := by
    unfold solve19
    rw [show (a.rem p).coeff 19/a.e.coeff 6=x.b₁ by
      apply (div_eq_iff ha).mpr
      rw [bz 19 (by decide)] at r19; linarith only [r19],xb]
  have rmid : solveMiddle p b=c := by
    rw [show (b.middle x.b₀ x.d₂ x.d₁).rem p=c.rem p by rfl,cz _ (by decide)] at r18 r17 r15
    have vals := (affine_rows_iff (b.coeffA p) (b.e.coeff 6) (b.e.coeff 5) (b.e.coeff 3)
      (b.u+b.s) (b.v+b.t) b.u b.v x.b₀ x.d₂ x.d₁ ((b.rem p).coeff 18) ((b.rem p).coeff 17)
      ((b.rem p).coeff 15) hw (lambda_formula b ▸ hb)).mp
      ⟨by linarith only [r18],by linarith only [r17],by linarith only [r15]⟩
    rw [←lambda_formula] at vals
    obtain ⟨v0,v2,v1⟩ := vals
    dsimp only [solveMiddle]
    rw [←v0,←v2,←v1]
  have final : solve11 p c=x := by
    unfold solve11
    rw [coeff_zero,eq_comm,sub_eq_zero] at row11
    rw [show (c.rem p).coeff 11/(c.coeffA p*c.delta)=x.d₀ from
      ((constant_recovery _ _ _ _ hca hcd).mp row11).symm,endEq]
  constructor
  · dsimp only [SixAccepts]
    rw [upper,seed,rmid,final]
    exact ⟨ha,hb,hw,hcd,hca,fun j _ => by rw [hit,coeff_zero]⟩
  · unfold sixPoint; rw [upper,seed,rmid,final]

/-! ### Pointwise equivalence on the projected regular stratum -/

/-- Polynomial in the actual source weights, over any commutative ring.
The octic and degree-twelve polynomials here use exactly the raw wire's
registers, before any inverse has been performed. -/
def registerPair {K : Type*} [CommRing K] (z : Fin 35 → K) : K[X] × K[X] :=
  let a : K[X] := X*X
  let b := (a+C (z 0)*X)*(a+C (z 1)*X)
  let g := (b+C (z 2)*X+C (z 3)*a)*(b+C (z 4)*X+C (z 5)*a)
  let d := (b+C (z 6)*X+C (z 7)*a)*(g+C (z 8)*X+C (z 9)*a+C (z 10)*b)
  (g+C (z 11)*X+C (z 12)*a+C (z 13)*b+C (z 26),
   d+C (z 18)*X+C (z 19)*a+C (z 20)*b+C (z 21)*g+C (z 33))

def guardValue {K : Type*} [CommRing K] (c d p : K[X]) : K :=
  let u := c.coeff 6
  let v := c.coeff 5
  let s := d.coeff 10-u
  let t := d.coeff 9-v
  let q := d.coeff 8-c.coeff 4-u*s
  let E := d-c*(X^4+C s*X^2+C t*X+C q)
  let delta := c.coeff 3-u*t-v*s+2*s*t
  let lambda := E.coeff 3+(s-u)*E.coeff 5+(t-v)*E.coeff 6
  delta*E.coeff 6*lambda*(p-c*d^2).coeff 28

def sourceGuard {K : Type*} [CommRing K] (z : Fin 35 → K) : K :=
  guardValue (registerPair z).1 (registerPair z).2 (Rank32.wire .product20 (fun i=>C (z i)) X)

private theorem reg_guard (x : BPoint) (p : ℝ[X]) :
    guardValue x.c x.d p = x.delta*x.e.coeff 6*x.lambda*x.coeffA p := by
  obtain ⟨_,_,c6,c5⟩ := x.ctable
  obtain ⟨_,_,d10,d9⟩ := x.dtable
  have c4 : x.c.coeff 4=x.b₄ := by simp only [BPoint.c,oct,low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have c3 : x.c.coeff 3=x.w := by simp only [BPoint.c,oct,low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have d8 : x.d.coeff 8=x.d₈ := by simp only [BPoint.d,twelve,low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  simp only [guardValue,c6,c5,d10,d9,c4,c3,d8,add_sub_cancel_left]
  rfl

private theorem reg_guard_ne (x : BPoint) (p : ℝ[X]) : guardValue x.c x.d p≠0 ↔ StrongAt x p := by
  rw [reg_guard]
  simp [StrongAt,and_assoc]

/-- The extra inverse guards are predicates of a source, projected to
targets by existential quantification. -/
def RegularProduct20 (p : ℝ[X]) : Prop :=
  ∃ z : Fin 35 → ℝ, p=Rank32.wire .product20 (fun i=>C (z i)) X ∧ sourceGuard z≠0

theorem regular_product20_iff_six (p : ℝ[X]) (hp : p.natDegree≤32) (hm : p.coeff 32=1) (hc : p.coeff 31=0) :
    RegularProduct20 p ↔ ∃ f : SixCoordinates, SixAccepts p f := by
  constructor
  · rintro ⟨z,eq,good⟩
    obtain ⟨a,b⟩ := wire_heads z
    rw [← eq] at a b
    have one := a.symm.trans hm
    rw [one,one_mul,hc] at b
    obtain ⟨u,v,w,s,t,b₀,b₁,b₂,b₄,d₈,d₆,d₅,d₄,d₃,d₂,d₁,d₀,Ceq,Deq⟩ :=
      wire_prefix_coordinates z (by linarith only [b])
    let x : BPoint := ⟨u,v,w,s,t,b₀,b₁,b₂,b₄,d₈,d₆,d₅,d₄,d₃,d₂,d₁,d₀⟩
    change wireC z=x.c at Ceq
    change wireD z=x.d at Deq
    change guardValue (wireC z) (wireD z) _ ≠ 0 at good
    rw [← eq,Ceq,Deq] at good
    have ⟨ch,dh⟩ := x.topPair
    have hit : x.rem p=0 := by
      apply (bModel_iff p _ _ ch.monic dh.monic ch.deg dh.deg).mpr
      rw [← Ceq,← Deq,eq]
      exact product20_centered z (eq ▸ hm) (eq ▸ hc)
    exact ⟨x.free,(recovers_witness x p ((reg_guard_ne ..).mp good) hit).1⟩
  · rintro ⟨f,accept⟩
    let x := sixPoint p f
    have good : StrongAt x p := accepted_strong _ _ accept
    have hit : x.rem p=0 := accepted_rem _ hp hm hc _ accept
    obtain ⟨z,eq,Ceq,Deq,_,_⟩ := wire_of_peel_zero p x.u x.v x.w x.s x.t x.b₀ x.b₁ x.b₂ x.b₄ x.d₈
      x.d₆ x.d₅ x.d₄ x.d₃ x.d₂ x.d₁ x.d₀ good.1 hit
    refine ⟨z,eq,?_⟩
    change guardValue (wireC z) (wireD z) _ ≠ 0
    change wireC z=x.c at Ceq
    change wireD z=x.d at Deq
    rw [Ceq,Deq,← eq]
    exact (reg_guard_ne x p).mpr good

/-- This is the projection of the regular stratum into the previously
verified Δ-only guarded effective model. -/
theorem effective_of_six (p : ℝ[X]) (hp : p.natDegree≤32) (hm : p.coeff 32=1) (hc : p.coeff 31=0)
    (h : ∃ f : SixCoordinates, SixAccepts p f) : GuardedEffective p := by
  obtain ⟨f,accept⟩ := h
  let x := sixPoint p f
  exact ⟨x.u,x.v,x.w,x.s,x.t,x.b₀,x.b₁,x.b₂,x.b₄,x.d₈,x.d₆,x.d₅,x.d₄,x.d₃,x.d₂,x.d₁,x.d₀,
    (accepted_strong p f accept).1,accepted_rem p hp hm hc f accept⟩

private theorem map_wire_polys {K L : Type*} [CommRing K] [CommRing L] (φ : K→+*L) (z : Fin 35→K) :
    (Rank32.wire .product20 (fun i=>C (z i)) X).map φ =
    Rank32.wire .product20 (fun i=>C (φ (z i))) X := by
  simp only [Rank32.wire,Polynomial.map_add,Polynomial.map_mul,map_C,map_X]

private theorem sourceGuard_map {K L : Type*} [CommRing K] [CommRing L] (φ : K→+*L) (z : Fin 35→K) :
    φ (sourceGuard z)=sourceGuard (fun i=>φ (z i)) := by
  let c := (registerPair z).1
  let d := (registerPair z).2
  let p := Rank32.wire .product20 (fun i=>C (z i)) X
  have cm : c.map φ = (registerPair (fun i=>φ (z i))).1 := by
    simp [registerPair,c,Polynomial.map_add,Polynomial.map_mul]
  have dm : d.map φ = (registerPair (fun i=>φ (z i))).2 := by
    simp [registerPair,d,Polynomial.map_add,Polynomial.map_mul]
  have pm := map_wire_polys φ z
  change φ (guardValue c d p)=guardValue _ _ _
  rw [← cm,← dm,← pm]
  simp only [guardValue,coeff_map,map_add,map_mul,map_sub,map_ofNat,map_pow,
    ← Polynomial.map_pow,← Polynomial.map_mul,← Polynomial.map_add,← Polynomial.map_sub,
    ← map_C,← map_X φ,coeff_map]
  rfl

theorem exists_good_weights :
    ∃ z : Fin 35→ℝ, z 34=1 ∧ z 0+z 1=0 ∧ sourceGuard z≠0 := by
  let x : BPoint := ⟨0,0,1,0,0,0,0,0,0,0,1,0,0,1,0,0,0⟩
  let p := x.c*x.d^2+x.d*(x.c*x.c)
  have ch := x.topPair.1
  have dh := x.topPair.2
  have a : x.coeffA p=1 := by
    have top := dh.mul (ch.mul ch)
    change (x.c*x.d^2+x.d*(x.c*x.c)-x.c*x.d^2).coeff 28=1
    rw [add_sub_cancel_left,← show (x.d*(x.c*x.c)).natDegree=28 from top.deg,coeff_natDegree,top.monic.leadingCoeff]
  have nonzero : StrongAt x p := by
    norm_num [StrongAt,BPoint.delta,prefixDelta,BPoint.lambda,BPoint.eThree,BPoint.eFive,BPoint.eSix,
      BPoint.q,tSix,a,x]
  have hit : x.rem p=0 := by
    apply (bModel_iff p _ _ ch.monic dh.monic ch.deg dh.deg).mpr
    refine ⟨[1,0,0,0,0,0,0,0,0,0,0,0,0,0],rfl,?_⟩
    simp [bBasis,linearPart,p]
  obtain ⟨z,eq,Ceq,Deq,hm,hc⟩ := wire_of_peel_zero p x.u x.v x.w x.s x.t x.b₀ x.b₁ x.b₂ x.b₄ x.d₈
    x.d₆ x.d₅ x.d₄ x.d₃ x.d₂ x.d₁ x.d₀ nonzero.1 hit
  refine ⟨z,hm,hc,?_⟩
  change guardValue (wireC z) (wireD z) _≠0
  change wireC z=x.c at Ceq
  change wireD z=x.d at Deq
  rw [Ceq,Deq,← eq]
  exact (reg_guard_ne x p).mpr nonzero

/-! ### Density of regular weights in the centered raw source -/

def normalizedSources : Set (Fin 35 → ℝ) := {z | z 34=1 ∧ z 0+z 1=0}
def regularSources : Set (Fin 35 → ℝ) := {z | z ∈ normalizedSources ∧ sourceGuard z≠0}

/-- Retraction onto the actual centered-monic affine plane of raw weights. -/
def normalizeWeights {K : Type*} [CommRing K] (z : Fin 35→K) (i : Fin 35) : K :=
  if i=34 then 1 else if i=1 then -z 0 else z i

def sourceGuardPolynomial : MvPolynomial (Fin 35) ℝ :=
  sourceGuard (normalizeWeights (fun i=>MvPolynomial.X i))

private theorem normalized_mem (z : Fin 35→ℝ) : normalizeWeights z∈normalizedSources := by
  simp [normalizedSources,normalizeWeights,show (0 : Fin 35)≠34 by decide,show (1 : Fin 35)≠34 by decide]

private theorem normalized_fix (z : Fin 35→ℝ) (h : z∈normalizedSources) : normalizeWeights z=z := by
  obtain ⟨one,sum⟩ := h
  funext i
  by_cases a : i=34
  · subst i; simp [normalizeWeights,one]
  by_cases b : i=1
  · subst i; simp [normalizeWeights,show (1 : Fin 35)≠34 by decide]; linarith only [sum]
  · simp [normalizeWeights,a,b]

theorem sourceGuardPolynomial_eval (z : Fin 35→ℝ) :
    MvPolynomial.eval z sourceGuardPolynomial = sourceGuard (normalizeWeights z) := by
  rw [sourceGuardPolynomial,sourceGuard_map]
  congr 1; funext i
  by_cases a : i=34 <;> by_cases b : i=1 <;> simp [normalizeWeights,a,b]

theorem sourceGuardPolynomial_ne_zero : sourceGuardPolynomial≠0 := by
  obtain ⟨z,one,center,good⟩ := exists_good_weights
  intro eq
  have e := sourceGuardPolynomial_eval z
  rw [eq,map_zero,normalized_fix z ⟨one,center⟩] at e
  exact good e.symm

theorem closure_regularSources : closure regularSources = normalizedSources := by
  have closed : IsClosed normalizedSources := (isClosed_eq (continuous_apply 34) continuous_const).inter
    (isClosed_eq ((continuous_apply 0).add (continuous_apply 1)) continuous_const)
  apply le_antisymm (closure_minimal (fun _ h => h.1) closed)
  let A := {y : Fin 35→ℝ | MvPolynomial.eval y sourceGuardPolynomial ≠ 0}
  have den : Dense A := by
    intro y
    by_contra missing
    apply sourceGuardPolynomial_ne_zero
    apply Dimension.zero_of_vanish_on_open _ isClosed_closure.isOpen_compl ⟨y,missing⟩
    intro z hz
    by_contra nz
    exact hz (subset_closure (show z∈A from nz))
  have cont : Continuous (normalizeWeights (K:=ℝ)) := by
    apply continuous_pi; intro i
    by_cases a : i=34 <;> by_cases b : i=1 <;> simp [normalizeWeights,a,b] <;> fun_prop
  have img : (normalizeWeights (K:=ℝ)) '' A ⊆ regularSources := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨normalized_mem z,(sourceGuardPolynomial_eval z) ▸ hz⟩
  intro z hz
  rw [← normalized_fix z hz]
  exact closure_mono img (image_closure_subset_closure_image cont ⟨z,den z,rfl⟩)

def wireVector (z : Fin 35→ℝ) (i : Fin 33) : ℝ :=
  (Rank32.wire .product20 (fun i=>C (z i)) X).coeff i

private theorem wireVector_cont : Continuous wireVector := by
  apply continuous_pi
  intro i
  let g : (MvPolynomial (Fin 35) ℝ)[X] :=
    Rank32.wire .product20 (fun j=>C (MvPolynomial.X j)) X
  have e (z : Fin 35→ℝ) : wireVector z i = MvPolynomial.eval z (g.coeff i) := by
    have m := map_wire_polys (MvPolynomial.eval z) (fun j=>MvPolynomial.X j)
    change g.map (MvPolynomial.eval z) = _ at m
    rw [← coeff_map,m]
    simp [wireVector]
  simp_rw [e]
  exact MvPolynomial.continuous_eval _

def sixBOutputs : Set (Fin 33→ℝ) :=
  {y | ∃ p : ℝ[X], p.natDegree≤32 ∧ p.coeff 32=1 ∧ p.coeff 31=0 ∧
    (∃ f : SixCoordinates, SixAccepts p f) ∧ ∀ i : Fin 33, y i=p.coeff i}

theorem centered_image : centeredBOutputs = wireVector '' normalizedSources := by
  ext y
  constructor
  · rintro ⟨z,one,center,e⟩
    exact ⟨z,⟨one,center⟩,(funext e).symm⟩
  · rintro ⟨z,⟨one,center⟩,rfl⟩
    exact ⟨z,one,center,fun _=>rfl⟩

theorem six_image : sixBOutputs = wireVector '' regularSources := by
  ext y
  constructor
  · rintro ⟨p,hp,hm,hc,six,coords⟩
    obtain ⟨z,e,good⟩ := (regular_product20_iff_six p hp hm hc).mpr six
    have ⟨one,center⟩ := wire_heads z
    rw [← e] at one center
    have h := one.symm.trans hm
    rw [h,one_mul,hc] at center
    exact ⟨z,⟨⟨h,by linarith only [center]⟩,good⟩,funext fun i=>by rw [coords i,e]; rfl⟩
  · rintro ⟨z,⟨⟨hm,hc⟩,good⟩,rfl⟩
    let p := Rank32.wire .product20 (fun i=>C (z i)) X
    have d : p.natDegree≤32 := Rank32.wire_degree _ _
    obtain ⟨one,center⟩ := wire_heads z
    have e : p.coeff 32=1 := one.trans hm
    have f : p.coeff 31=0 := by simpa only [hc,mul_zero] using center
    exact ⟨p,d,e,f,(regular_product20_iff_six p d e f).mp ⟨z,rfl,good⟩,fun _=>rfl⟩

/-- All four inverse guards may be imposed when taking the coefficient
closure of the monic centered product20 chart. This follows from a
nonzero polynomial on its actual raw parameter plane. -/
theorem closure_sixBOutputs : closure sixBOutputs = closure centeredBOutputs := by
  rw [six_image,centered_image]
  apply le_antisymm (closure_mono (Set.image_mono (fun _ h=>h.1)))
  apply closure_minimal _ isClosed_closure
  rw [← closure_regularSources]
  exact image_closure_subset_closure_image wireVector_cont

/-- The seventeen-coordinate side of the regular exact-membership theorem. -/
def RegularEffective (p : ℝ[X]) : Prop := ∃ x : BPoint, StrongAt x p ∧ x.rem p=0

theorem regular_effective_iff_six (p : ℝ[X]) (hp : p.natDegree≤32) (hm : p.coeff 32=1)
    (hc : p.coeff 31=0) : RegularEffective p ↔ ∃ f : SixCoordinates, SixAccepts p f := by
  constructor
  · rintro ⟨x,good,hit⟩; exact ⟨x.free,(recovers_witness x p good hit).1⟩
  · rintro ⟨f,pass⟩; exact ⟨sixPoint p f,accepted_strong p f pass,accepted_rem p hp hm hc f pass⟩

theorem regular_product20_iff_effective (p : ℝ[X]) (hp : p.natDegree≤32) (hm : p.coeff 32=1)
    (hc : p.coeff 31=0) : RegularProduct20 p ↔ RegularEffective p :=
  (regular_product20_iff_six p hp hm hc).trans (regular_effective_iff_six p hp hm hc).symm

theorem regular_product20_guarded (p : ℝ[X]) (hp : p.natDegree≤32) (hm : p.coeff 32=1)
    (hc : p.coeff 31=0) (good : RegularProduct20 p) : GuardedProduct20 p :=
  (guarded_product20_iff p hm hc).mpr
    (effective_of_six p hp hm hc ((regular_product20_iff_six p hp hm hc).mp good))

#print axioms middle_rows
#print axioms constant_rows
#print axioms regular_effective_iff_six
#print axioms regular_product20_iff_six
#print axioms regular_product20_iff_effective
#print axioms regular_product20_guarded
#print axioms sourceGuardPolynomial_ne_zero
#print axioms closure_regularSources
#print axioms closure_sixBOutputs
#print axioms closure_guardedBOutputs
#print axioms guarded_product20_iff
#print axioms c1_zero_iff
#print axioms zero_iff_seventeen
#print axioms product20_gives_zero_remainder
#print axioms computes_of_peel_zero
#print axioms bModel_iff
#print axioms two_products
#print axioms affine_rows_iff
end
end MultiplicationBudget.Degree32BLinear
