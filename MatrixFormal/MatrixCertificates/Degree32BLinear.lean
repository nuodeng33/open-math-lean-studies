import MatrixCertificates.MultiplicationOcticSection
import MatrixCertificates.MultiplicationRank32Model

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
