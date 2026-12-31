import PolarResidue

namespace Polar.Residue

def combine : Row → Row → Row
  | [], y => y
  | a::x, [] => a::x
  | a::x, b::y => (a+b)::combine x y

def conv : Row → Row → Row
  | [], _ => []
  | a::x, y => combine (y.map (a*·)) (0::conv x y)

def Cap (x : Row) (L : ℕ) : Prop := ∀ a ∈ x, a ≤ L

theorem combine_pack (x y : Row) : pack (combine x y) = pack x + pack y := by
  induction x generalizing y with
  | nil => simp [combine,pack]
  | cons a x ih =>
    cases y with
    | nil => simp [combine,pack]
    | cons b y =>
      change a+b+65536*pack (combine x y) =
          (a+65536*pack x)+(b+65536*pack y)
      rw [ih, Nat.mul_add]
      omega

theorem scale_pack (x : Row) (a : ℕ) : pack (x.map (a*·)) = a*pack x := by
  induction x with
  | nil => simp [pack]
  | cons b x ih =>
    change a*b+65536*pack (x.map (a*·)) = a*(b+65536*pack x)
    rw [ih,Nat.mul_add a b]
    ac_rfl

theorem conv_pack (x y : Row) : pack (conv x y) = pack x * pack y := by
  induction x with
  | nil => simp [conv,pack]
  | cons a x ih =>
    rw [conv, combine_pack,scale_pack]
    change a*pack y+(0+65536*pack (conv x y)) = (a+65536*pack x)*pack y
    rw [ih,Nat.add_mul,Nat.zero_add]
    ac_rfl

theorem cap_scale {x : Row} {a L : ℕ} (h : Cap x L) : Cap (x.map (a*·)) (a*L) := by
  intro b hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  exact Nat.mul_le_mul_left a (h c hc)

theorem cap_add {x y : Row} {A B : ℕ} (hx : Cap x A) (hy : Cap y B) :
    Cap (combine x y) (A+B) := by
  induction x generalizing y with
  | nil =>
    intro a ha
    exact Nat.le_trans (hy a ha) (Nat.le_add_left _ _)
  | cons a x ih =>
    cases y with
    | nil =>
      intro b hb
      exact Nat.le_trans (hx b hb) (Nat.le_add_right _ _)
    | cons b y =>
      intro c hc
      rcases List.mem_cons.mp hc with he | ht
      · rw [he]
        exact Nat.add_le_add (hx a (by simp)) (hy b (by simp))
      · exact ih (fun u hu => hx u (by simp [hu])) (fun u hu => hy u (by simp [hu])) c ht

theorem cap_conv {x y : Row} (hx : Cap x 30) (hy : Cap y 30) :
    Cap (conv x y) (900*x.length) := by
  induction x with
  | nil => simp [Cap,conv]
  | cons a x ih =>
    have hh := ih (fun u hu => hx u (by simp [hu]))
    have ht : Cap (0::conv x y) (900*x.length) := by
      intro c hc
      rcases List.mem_cons.mp hc with he | hm
      · omega
      · exact hh c hm
    have ha := hx a (by simp)
    have hc := cap_add (cap_scale (a:=a) hy) ht
    intro c h
    have he := hc c h
    rw [List.length_cons]
    omega

theorem unpack {x y : Row} (hx : Cap x 65535) (hy : Cap y 65535)
    (hp : pack x = pack y) (i : ℕ) : coeff x i=coeff y i := by
  have hsplit (z : Row) : pack z = coeff z 0 + 65536*pack z.tail := by
    cases z <;> rfl
  have hfirst (z : Row) (hz : Cap z 65535) : coeff z 0 ≤ 65535 := by
    cases z with
    | nil => exact Nat.zero_le _
    | cons a z => exact hz a (by simp)
  have ht (z : Row) (hz : Cap z 65535) : Cap z.tail 65535 := by
    intro a ha
    exact hz a (List.mem_of_mem_tail ha)
  induction i generalizing x y with
  | zero =>
    have ha := hfirst x hx
    have hb := hfirst y hy
    rw [hsplit x,hsplit y] at hp
    omega
  | succ i ih =>
    have he (z : Row) : coeff z (i+1)=coeff z.tail i := by
      cases z <;> simp [coeff]
    have ha := hfirst x hx
    have hb := hfirst y hy
    rw [hsplit x,hsplit y] at hp
    rw [he x,he y]
    exact ih (ht x hx) (ht y hy) (by omega)

theorem sum_coeff (x y : Row) (i : ℕ) :
    coeff (combine x y) i=coeff x i+coeff y i := by
  induction x generalizing y i with
  | nil => simp [combine,coeff]
  | cons a x ih =>
    cases y with
    | nil => simp [combine,coeff]
    | cons b y =>
      cases i with
      | zero => rfl
      | succ i => exact ih y i

theorem map_coeff (z : Row) (i a : ℕ) :
    coeff (z.map (a*·)) i=a*coeff z i := by
  induction z generalizing i with
  | nil => simp [coeff]
  | cons b z ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem unbound {z : Row} {i M : ℕ} (h : bounded z i M=true) :
    z.length=i ∧ Cap z M := by
  simp only [bounded,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
  exact h

theorem decode {x y z q t : Row} (h : relation x y z q t=true) (i : ℕ) :
    coeff (combine (conv x y) (conv P q)) i % 31 = coeff z i := by
  simp only [relation,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hx,hy⟩,hz⟩,hq⟩,ht⟩,he⟩ := h
  have ha := unbound hx
  have hb := unbound hy
  have hc := unbound hz
  have hd := unbound hq
  have hf := unbound ht
  have hp := unbound (show bounded P 21 30=true by decide +kernel)
  have h₁ := cap_add (cap_conv ha.2 hb.2) (cap_conv hp.2 hd.2)
  rw [ha.1,hp.1] at h₁
  have h₂ := cap_add hc.2 (cap_scale (a:=31) hf.2)
  have hz₀ : coeff z i < 31 := by
    unfold coeff
    cases hu : z[i]? with
    | none => exact Nat.zero_lt_succ _
    | some u =>
      have hmem : u ∈ z := List.mem_of_getElem? hu
      exact Nat.lt_succ_of_le (hc.2 u hmem)
  have h₃ := unpack (x:=combine (conv x y) (conv P q)) (y:=combine z (t.map (31*·)))
      (fun a ha => Nat.le_trans (h₁ a ha) (by decide))
      (fun b hb => Nat.le_trans (h₂ b hb) (by decide))
      (by rw [combine_pack,conv_pack,conv_pack,combine_pack,scale_pack,he]) i
  rw [h₃,sum_coeff,map_coeff,Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod,
      Nat.mod_eq_of_lt hz₀]

theorem all_relations :
    ∀ x y z q t, (x,y,z,q,t) ∈ jobs →
      ∀ i, coeff (combine (conv x y) (conv P q)) i % 31 = coeff z i := by
  intro x y z q t h
  exact decode (List.all_eq_true.mp relations (x,y,z,q,t) h)

end Polar.Residue
