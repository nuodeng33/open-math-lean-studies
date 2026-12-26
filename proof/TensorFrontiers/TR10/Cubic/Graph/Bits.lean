module

public import TensorFrontiers.TR10.Cubic.Normalize.Localize

/-! Finite vertex masks and traversal with an untrusted index table. -/

@[expose] public section
set_option autoImplicit false
open Finset
open TensorFrontiers.TR10.Cubic.Normalize

namespace TensorFrontiers.TR10.Cubic.Graph

variable {n m : ℕ}

/-- A vertex mask has its low bit at vertex zero. -/
def bit (i : Fin n) : ℕ := 1 <<< i.val

def has (s : ℕ) (i : Fin n) : Prop := s.testBit i.val = true

@[simp] theorem has_bit {i j : Fin n} : has (bit i) j ↔ i = j := by
  simp [has, bit, Nat.one_shiftLeft, Nat.testBit_two_pow, Fin.ext_iff]

@[simp] theorem has_or {x y : ℕ} {i : Fin n} :
    has (x ||| y) i ↔ has x i ∨ has y i := by
  simp [has, Nat.testBit_or]

@[simp] theorem has_and {x y : ℕ} {i : Fin n} :
    has (x &&& y) i ↔ has x i ∧ has y i := by
  simp [has, Nat.testBit_and]

@[simp] theorem no_has_zero (i : Fin n) : ¬has 0 i := by simp [has]

theorem has_toggle {x : ℕ} {i j : Fin n} (h : i ≠ j) :
    has (x ^^^ bit i) j ↔ has x j := by
  have hh : (bit i).testBit j.val = false := Bool.eq_false_iff.mpr (mt has_bit.mp h)
  simp [has, Nat.testBit_xor, hh]

theorem no_has_toggle {x : ℕ} {i : Fin n} (hn : has x i) :
    ¬has (x ^^^ bit i) i := by
  have hb : has (bit i) i := has_bit.mpr rfl
  unfold has at *
  simp [Nat.testBit_xor, hn, hb]

/-- Keep precisely the bits at positions strictly above i. -/
def higher (a : Fin n → ℕ) (i : Fin n) : ℕ :=
  (a i >>> (i.val + 1)) <<< (i.val + 1)

theorem has_higher {a : Fin n → ℕ} {i j : Fin n} :
    has (higher a i) j ↔ i < j ∧ has (a i) j := by
  unfold has higher
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : i < j
  · rw [Nat.add_sub_of_le (show i.val + 1 ≤ j.val by omega)]
    exact and_congr (by omega) Iff.rfl
  · simp [h, show ¬j.val ≥ i.val + 1 by omega]

def combine {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | i :: is => f i ||| combine f is

theorem has_combine {α : Type} {f : α → ℕ} {xs : List α} {j : Fin n} :
    has (combine f xs) j ↔ ∃ x ∈ xs, has (f x) j := by
  induction xs with
  | nil => simp [combine]
  | cons x xs ih => simp [combine, ih]

/-- Candidate inverse at residues 2^i modulo 1451 for i < 1428.
Every use is verified. An arbitrary table gives the same soundness theorem. -/
def inverseTable : ℕ :=
  0xb556b0615aed1c3151c5b0e5da41390c63f28e8d35b2001cc562692aa09d2a20c8ee47e923a3d3146a1165b51bc0058e733142b1c32694bd554c1527702551a210ca6e5dd32e1fc898921aba3ebba6352a1aadb48b8345b65ba3843d0000bac7b77734c8e28945ac8e021992d6971657b3525541aa0b251278fd2053435491311102a0cd364dd1fb77737597c241fec6913d8324b29cd61dca415c577b1498e6fa95a3f1ad51db70812310ac1a8005b8684b7a0f8e27fe1f19500044417825b2155dbc50a7374dd924ef8a4efca34b7aca2e9c09888687309755c6993a62d2175ef385a983c5573343587a82e5952905627aad9faa8a816ccda20f954b30a26c06446da815b7d0cf1266d4a43770a0fe5547787266f162660d9e12b64200f198dc6045040ec248724cd76540af35af24eed0fa431eeb93925e0c798a90c990710dfa93a5918d205401aeb96a41e56de8ac4138923237a1641e06c418003a05ba030d10ed2e161d0825e8e4a610018087f228cb2c900033c8921d0604a4131d8b2341aac0526f2d8285d3c738b169c26564b2ae780008a74c5e00c928e2ca5c269accf7c5da387046c0c488d86a9f4e68a625ef32aeb2969ac3e752858b67810c2335f11a2712be6a94481ecaf558536672fd0d94903dc00830280b33074a71f82bcf427c56d5bbe97ed5d545ba68189159a2d368ae547d00054cede61c6d89cbce039b7448bb1b596c058c85bf4570d0fca254d79b6c6252d6f3795161499f3fa43eaad3577a2e0e54e79bf32cb1ab4663301b444784c71db2bc4202d6de3c7963870a30ae34523708200ab0aa5a440cd24f411af2c39534bc583dd35c9ede530d3bd19a8814ba4427a3e159ae690dc9bb55e2ba98fbf062d50c868b69932f8e2b593803694a502a5a9e63209c482ba2a0cbc1b09dd73275a9352cf30126e1535163ae1067a1c526d2340506fd1785adca0f99006f53c83a590008b9d0d6a5bcec006c963462147749b2e27aac41f5422e312fbe38e69bd4c842402470c084b88005a4581d32e385650bf0014646829f2270bd0f1a8062dd09524e04f084eca3cb2464a83cb4ab20e4298f66f5545b0c84a184269eb8673a96d631d5a720013308a64c8c2563fd9e2e8c001b48a95b2992b1782b80653da290ec859cff97203d3518dacf261f00481786951c8f370621cd8bd73143c04709186d2753f15239c5cc538942607b1e685dabd6299543969c7dd8820b9d684d434a08b8e38f08e94329851a2815f2f9634cd39c71d55f9556aa9c689c9207ca6e581d155a110a720799e80d7f1760da47a92b3e0f860e008aa83213450b022cf109840974a80623fcfa0b12367a93327e07cae17a570665f51ef7ee38ebb57c518b31d3bd081a3052307166a0016a06068d46dcb1381f63480056154ea85dc1229884563758d89f0c57a414810880dc32d44a6a976d296d80ccb6c3c05add9911446fe4b22c3510d2941f9b428960a66c1fa9b908d8cd8294c76eb831337a8faa3080854000d020e3fc65088024aad4269b4ee77d2d85c98739756e742169c00ee660792c81555aa896643e260c056d2df2244a384f54ce41616ccd8de2c5f205219ae0ae79143a3d39163a42ce1a928c54fd721e4454e206ec1d20ae7c058ecb0c9754b97f912b206721c25075e828516bf4ed62264954002980c81629a1ef23735e2313e0a5796ca1872843be8ca33abda232b8a62fca46ffc4fb068fb3ccad3e8ae8e95222d2728001db46c5e46d97596b641159f8cd662f5baa219e21d4d05bce6994ace5fc4638cf0dad478382b886d80952a33281ac2a5cf713d30c8ca5284e958484ed174befa842d65eb581b34053c09b5cf2ed3b274a94046a63ad3ce9b009d166e263ea725845b5a5d7c95109268f49f4716f89370412361280a81c1c02fa8c29e85c69db9a4d8408ecc8cb30703d6a8483210e152d1d400022517bfc7446ceb5ab05bef65d8cfe01c6324b8473483c8433d61de2424e1512e424cf585cb130e0fb20a42527dc68e84c0a01f24d28e85513849153474021a064045d48eb3d3042a4263018822580bcf99184c80f1793307b87157b596f3c6007000017e8d1371a3581501212296321841343ecb0d4d280650edba943256d4127b410507e6115813b4c491e87fb26834c9823a113b65a986ab48541d0780a8a207bc046f728aa91606c517a428ada1ae4085291a7c78dc3c1c73c3ad2e17e58e86ceb050a7498c000c74ce8d8458a464ea0d18abc95abedff3059e4f9dd22d10011acda96a8ab356b699da67395594457851dd70808196b05edb0b29255dd9bee168d5e8009a9749cc083ac4d7454c7257ad12524c9f37c21002481b17aa74d324c4752c87a48270874c443fb364abdec4fd31611878bd511e5404905b86e8264f0e74ff344a9c9039e814ba33c150c004acf82625e0f6d7a79c1bc2f136abe482c5c1265749e1d14269ed00fc5806221f9060229d86150a07750f00e5095f8ba2b1c7a903c506c7517d43413d310c646a28d412bb5f4c11f32d08d45a66a19c9c91123b007580c28ab3ed6ac265393aba2895a499f207e0694e24b963204e93fa55d3f022bd429e169040e69a123d0233b5ff3dcbbd790dc4d48fc11a4c5059fd7f0fa084c207680457855a8f8345f0270c5144ae981acf2d066e21806612fb04c3aa4aa7c40ca4a900fe67dbd30b23964733a9ed5e09a4102815f8100752baa38bd8c4572b38cd0057d6ea4f82497f0f4872339aef03ebe87451a30d66804750921e8b3881c1cc6100348ecdc3900266c00400000

variable [NeZero n]

def pick (n : ℕ) [NeZero n] (x : ℕ) : Fin n :=
  let key := (x ^^^ (x &&& (x - 1))) % 1451
  Fin.ofNat n ((inverseTable >>> (11 * key)) &&& 2047)

/-- Walk the set bits by removing a proposed bit each time. The last
zero test certifies coverage regardless of the proposed indices. -/
def walk (P : Fin n → Bool) : ℕ → ℕ → Bool
  | 0, x => x == 0
  | k + 1, x =>
    if x == 0 then true
    else P (pick n x) && walk P k (x ^^^ bit (pick n x))

theorem walk_sound {P : Fin n → Bool} {k x : ℕ}
    (h : walk P k x = true) {j : Fin n} (hj : has x j) : P j = true := by
  induction k generalizing x with
  | zero => simp [walk] at h; simp [h] at hj
  | succ k ih =>
    have hx : x ≠ 0 := fun hz => no_has_zero j (hz ▸ hj)
    simp only [walk, beq_iff_eq, hx, ite_false, Bool.and_eq_true] at h
    by_cases eq : pick n x = j
    · exact eq ▸ h.1
    · exact ih h.2 ((has_toggle eq).mpr hj)

/-- The same walk also gives an upper bound by its fuel, without requiring
pairwise distinct proposals. -/
theorem walk_bound {P : Fin n → Bool} {k x : ℕ} {S : Finset (Fin n)}
    (h : walk P k x = true) (hs : ∀ j ∈ S, has x j) : S.card ≤ k := by
  induction k generalizing x S with
  | zero =>
    simp [walk] at h
    have he : S = ∅ := eq_empty_iff_forall_notMem.mpr
      fun j hj => no_has_zero j (h ▸ hs j hj)
    simp [he]
  | succ k ih =>
    by_cases hx : x = 0
    · have he : S = ∅ := eq_empty_iff_forall_notMem.mpr
        fun j hj => no_has_zero j (hx ▸ hs j hj)
      simp [he]
    simp only [walk, beq_iff_eq, hx, ite_false, Bool.and_eq_true] at h
    have hu : (S.erase (pick n x)).card ≤ k :=
      ih h.2 fun j hj => (has_toggle (Ne.symm (mem_erase.mp hj).1)).mpr
        (hs j (mem_erase.mp hj).2)
    by_cases hs' : pick n x ∈ S
    · rw [card_erase_of_mem hs'] at hu
      omega
    · rw [erase_eq_of_notMem hs'] at hu
      omega

/-- A listing used for exact cardinalities. Before emitting a vertex,
check that it occurs. A separate mask equality checks completeness. -/
def listing (n : ℕ) [NeZero n] : ℕ → ℕ → List (Fin n)
  | 0, _ => []
  | k + 1, x =>
    if x == 0 then []
    else if (x &&& bit (pick n x)) == bit (pick n x) then
      pick n x :: listing n k (x ^^^ bit (pick n x))
    else []

theorem listed_has {k x : ℕ} {j : Fin n} (h : j ∈ listing n k x) : has x j := by
  induction k generalizing x with
  | zero => simp [listing] at h
  | succ k ih =>
    rw [listing] at h
    split at h
    · simp at h
    split at h
    · rename_i he
      have hl : has x (pick n x) := (has_and.mp
        (show has (x &&& bit (pick n x)) (pick n x) by rw [beq_iff_eq.mp he]; simp)).1
      by_cases heq : pick n x = j
      · exact heq ▸ hl
      · exact (has_toggle heq).mp (ih ((List.mem_cons.mp h).resolve_left (Ne.symm heq)))
    · simp at h

theorem listing_nodup (n : ℕ) [NeZero n] (k x : ℕ) : (listing n k x).Nodup := by
  induction k generalizing x with
  | zero => simp [listing]
  | succ k ih =>
    rw [listing]
    split
    · exact .nil
    split
    · rename_i he
      have hl : has x (pick n x) := (has_and.mp
        (show has (x &&& bit (pick n x)) (pick n x) by rw [beq_iff_eq.mp he]; simp)).1
      exact List.nodup_cons.mpr ⟨fun hm => no_has_toggle hl (listed_has hm), ih _⟩
    · exact .nil

omit [NeZero n] in
theorem mem_combine_bits {xs : List (Fin n)} {j : Fin n} :
    has (combine bit xs) j ↔ j ∈ xs := by
  simp [has_combine]

end TensorFrontiers.TR10.Cubic.Graph
