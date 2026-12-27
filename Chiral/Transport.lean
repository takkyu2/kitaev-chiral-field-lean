module

public import Chiral.Patch

/-!
# Matching local matrix powers on an open rectangle
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Patch
open Matter FluxBound Bloch

variable {L : ℕ} [NeZero L]


/-- A single column, tested from both sublattices in an inner square. -/
def Agree (p : Cell L) (n : ℕ) (s : ℕ → ℕ → ℂ) (c : Point L) (v : ℂ)
    (d : ℕ) (A B : Op (Point L)) : Prop :=
  ∀ i j, d ≤ i → d ≤ j → i + d ≤ n → j + d ≤ n →
    (A (.inl (place p i j)) c * v = s i j * B (.inl (place p i j)) c) ∧
    (A (.inr (place p i j)) c * v = s i j * B (.inr (place p i j)) c)

def Transport (p : Cell L) (n : ℕ) (s : ℕ → ℕ → ℂ) (c : Point L) (v : ℂ)
    (k : ℕ) (U V : Op (Point L)) : Prop :=
  ∀ ⦃d A B⦄, Agree p n s c v d A B → Agree p n s c v (d+k) (U*A) (V*B)

variable {p : Cell L} {n k l d : ℕ} {s : ℕ → ℕ → ℂ} {c : Point L} {v : ℂ}
  {A B U V U' V' : Op (Point L)} {a a' b b' : Field L}

omit [NeZero L] in
theorem Agree.mono (h : Agree p n s c v d A B) (he : d ≤ k) :
    Agree p n s c v k A B :=
  fun i j _ _ _ _ => h i j (by omega) (by omega) (by omega) (by omega)

theorem Transport.mono (h : Transport p n s c v k U V) (he : k ≤ l) :
    Transport p n s c v l U V :=
  fun _ _ _ ha => (h ha).mono (by omega)

theorem Transport.mul (h : Transport p n s c v k U V)
    (h' : Transport p n s c v l U' V') : Transport p n s c v (k+l) (U*U') (V*V') := by
  intro t M N hm
  rw [mul_assoc,mul_assoc,show t+(k+l) = t+l+k by omega]
  exact h (h' hm)

theorem Transport.add (h : Transport p n s c v k U V)
    (h' : Transport p n s c v k U' V') : Transport p n s c v k (U+U') (V+V') := by
  intro t M N hm i j hi hj hi' hj'
  obtain ⟨e,f⟩ := h hm i j hi hj hi' hj'
  obtain ⟨g,l⟩ := h' hm i j hi hj hi' hj'
  rw [add_mul,add_mul]
  simp only [Matrix.add_apply,add_mul,mul_add,e,f,g,l,and_self]

theorem Transport.smul {α : Type} [Monoid α] [DistribMulAction α ℂ]
    [IsScalarTower α ℂ ℂ] [SMulCommClass α ℂ ℂ] (h : Transport p n s c v k U V)
    (r : α) : Transport p n s c v k (r • U) (r • V) := by
  intro t M N hm i j hi hj hi' hj'
  obtain ⟨e,f⟩ := h hm i j hi hj hi' hj'
  rw [Matrix.smul_mul,Matrix.smul_mul]
  simp only [Matrix.smul_apply,smul_mul_assoc,mul_smul_comm,e,f,and_self]

theorem Transport.pow (h : Transport p n s c v k U V) (m : ℕ) :
    Transport p n s c v (m*k) (U^m) (V^m) := by
  induction m with
  | zero =>
    intro t M N hm
    simpa using hm
  | succ m ih =>
    rw [Nat.succ_mul,pow_succ,pow_succ]
    exact ih.mul h

theorem onsite : Transport p n s c v 1 (link 1) (link 1) := by
  intro t M N hm i j hi hj hi' hj'
  obtain ⟨e,f⟩ := hm i j (by omega) (by omega) (by omega) (by omega)
  have hl (B : Op (Point L)) := link_forward 0 (fun _ => 1) B (place p i j) c
  have hr (B : Op (Point L)) := link_backward 0 (fun _ => 1) B (place p i j) c
  simp only [move_onsite,add_zero] at hl hr
  rw [hl,hl,hr,hr]
  constructor
  · rw [mul_assoc,f]; ring
  rw [mul_assoc,e]; ring

theorem along_h (ha : UnitField a) (ha' : UnitField a')
    (hs : ∀ i j, i < n → j ≤ n →
      s (i+1) j = s i j * ratioField a a' (place p i j)) :
    Transport p n s c v 1 (link (move ex a)) (link (move ex a')) := by
  intro t M N hm i j hi hj hi' hj'
  cases i with
  | zero => omega
  | succ i =>
    have hf := (hm (i+1+1) j (by omega) (by omega) (by omega) (by omega)).2
    have hg := (hm i j (by omega) (by omega) (by omega) (by omega)).1
    constructor
    · rw [link_forward,link_forward,← place_h,mul_assoc,hf,hs (i+1) j (by omega) (by omega),
        ← along_forward ha (a' := a') (place p (i+1) j)]
      ring
    rw [place_h,link_backward,link_backward,mul_assoc,hg,hs i j (by omega) (by omega),
      star_mul,star_mul,← along_backward ha' (a := a) (place p i j)]
    ring

theorem along_v (ha : UnitField a) (ha' : UnitField a')
    (hs : ∀ i j, i ≤ n → j < n →
      s i (j+1) = s i j * ratioField a a' (place p i j)) :
    Transport p n s c v 1 (link (move ey a)) (link (move ey a')) := by
  intro t M N hm i j hi hj hi' hj'
  cases j with
  | zero => omega
  | succ j =>
    have hf := (hm i (j+1+1) (by omega) (by omega) (by omega) (by omega)).2
    have hg := (hm i j (by omega) (by omega) (by omega) (by omega)).1
    constructor
    · rw [link_forward,link_forward,← place_v,mul_assoc,hf,hs i (j+1) (by omega) (by omega),
        ← along_forward ha (a' := a') (place p i (j+1))]
      ring
    rw [place_v,link_backward,link_backward,mul_assoc,hg,hs i j (by omega) (by omega),
      star_mul,star_mul,← along_backward ha' (a := a) (place p i j)]
    ring

theorem Transport.triple_product (h : Transport p n s c v 1 U V)
    (h' : Transport p n s c v 1 U' V') {Z Z' : Op (Point L)}
    (hz : Transport p n s c v 1 Z Z') :
    Transport p n s c v 2 (loop U U' Z) (loop V V' Z') :=
  ((h.mul h').add (h'.mul hz)).add (hz.mul h)

theorem Transport.chiral_link {X X' Y Y' : Op (Cell L)}
    (hX : Transport p n s c v 1 (link X) (link X'))
    (hY : Transport p n s c v 1 (link Y) (link Y')) :
    Transport p n s c v 2 (massOp X Y) (massOp X' Y') := by
  have hi := (onsite (p := p) (n := n) (s := s) (c := c) (v := v))
  have h : Transport p n s c v 2 (star (loop (link X) (link Y) (link 1)))
      (star (loop (link X') (link Y') (link 1))) := by
    simp only [loop,star_add,star_mul,link_star]
    exact ((hY.mul hX).add (hi.mul hY)).add (hX.mul hi)
  have hl := (hX.triple_product hY hi).add (h.smul (-1:ℂ))
  simpa only [massOp,current,sub_eq_add_neg,neg_one_smul] using hl.smul Complex.I

theorem Transport.scaled_lemma {X X' Y Y' : Op (Cell L)}
    (hX : Transport p n s c v 1 (link X) (link X'))
    (hY : Transport p n s c v 1 (link Y) (link Y')) (x y κ : ℝ) :
    Transport p n s c v 4 (scaled x y κ X Y) (scaled x y κ X' Y') := by
  have hK : Transport p n s c v 2 (kinetic x y X Y) (kinetic x y X' Y') :=
    ((onsite.add (hX.smul x)).add (hY.smul y)).mono (by decide)
  exact ((hK.add ((hX.chiral_link hY).smul κ)).pow 2).smul ((256:ℝ)⁻¹)

omit [NeZero L] in
theorem agree_id {r : ℕ} (hL : 2*r < L) (he : n = 2*r) (hc : place p r r = cell c) :
    Agree p n s c (s r r) 0 1 1 := by
  intro i j _ _ hi hj
  have h : place p i j = place p r r → i = r ∧ j = r :=
    place_injective (by omega) (by omega) (by omega) (by omega)
  by_cases hh : place p i j = cell c
  · obtain ⟨rfl,rfl⟩ := h (hh.trans hc.symm)
    simp [mul_comm]
  cases c <;> simp [cell] at hh <;> simp [hh]

theorem same_center {r : ℕ} (hL : 2*r < L) (he : n = 2*r) (hc : place p r r = cell c)
    (hs : ‖s r r‖ = 1) (h : Transport p n s c (s r r) k U V) (hk : k ≤ r) :
    U c c = V c c := by
  have hh := h (agree_id hL he hc) r r (by omega) (by omega) (by omega) (by omega)
  rw [hc,mul_one,mul_one] at hh
  have hn : s r r ≠ 0 := norm_ne_zero_iff.mp (hs.trans_ne one_ne_zero)
  apply mul_left_cancel₀ hn
  rw [mul_comm (s r r) (U c c)]
  cases c with
  | inl r => exact hh.1
  | inr r => exact hh.2

theorem transported_power {r : ℕ} (hL : 2*r < L) (ha : UnitField a)
    (hb : UnitField b) (ha' : UnitField a') (hb' : UnitField b') (x y κ : ℝ)
    (c : Point L)
    (hc : Clear (ratioField a a') (ratioField b b') (base (cell c) r) (2*r))
    (m : ℕ) (hm : m*4 ≤ r) :
    ((scaled x y κ (move ex a) (move ey b))^m) c c =
      ((scaled x y κ (move ex a') (move ey b'))^m) c c := by
  have hs := path_unit (ratio_unit ha ha') (ratio_unit hb hb') (base (cell c) r) r r
  apply same_center hL rfl (place_center (cell c) r) hs _ hm
  apply Transport.pow
  apply Transport.scaled_lemma
  · exact along_h ha ha' fun _ _ hi hj => path_h hc hi hj
  exact along_v hb hb' fun i j _ _ => path_v _ _ _ i j

end Patch
end Kitaev
