module

public import Chiral.Winding
public import Chiral.PhysicalCompare

/-!
# Outside a ball every string to the opposite corner acts in the commutant
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

/-! Periodic ring-distance identities used to control local supports on the torus. -/
section Distance
variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem ringDist_symm (s t : ZMod L) : ringDist s t = ringDist t s := min_comm _ _

theorem ringDist_sub_le (s t : ZMod L) : ringDist s t ≤ s.val + t.val := by
  unfold ringDist
  rcases le_total t.val s.val with h | h
  · rw [ZMod.val_sub h]; omega
  rw [ZMod.val_sub h]; omega

theorem ringDist_triangle (s t u : ZMod L) :
    ringDist s u ≤ ringDist s t + ringDist t u := by
  have h₁ := ZMod.val_add_le (s-t) (t-u)
  have h₂ := ZMod.val_add_le (u-t) (t-s)
  have h₃ := ringDist_sub_le (s-t) (u-t)
  have h₄ := ringDist_sub_le (t-s) (t-u)
  simp only [sub_add_sub_cancel,ringDist,sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_left] at *
  omega

omit [NeZero L] in
theorem ringDist_succ (s : ZMod L) : ringDist s (s+1) ≤ 1 := by
  refine (min_le_right _ _).trans ?_
  rw [add_sub_cancel_left, ← Nat.cast_one (R := ZMod L), ZMod.val_natCast]
  exact Nat.mod_le _ _

theorem ringDist_opposite (hL : 2 ≤ L) (x : ZMod L) :
    ringDist x (x + ((L/2 : ℕ) : ZMod L)) = L/2 := by
  have hv : ((↑(L/2 : ℕ) : ZMod L)).val = L/2 := ZMod.val_natCast_of_lt (by omega)
  have hn : (↑(L/2 : ℕ) : ZMod L) ≠ 0 := by
    intro he
    rw [he,ZMod.val_zero] at hv
    omega
  have : NeZero (↑(L/2 : ℕ) : ZMod L) := ⟨hn⟩
  rw [ringDist,add_sub_cancel_left,sub_add_eq_sub_sub,sub_self,zero_sub,
    ZMod.val_neg_of_ne_zero,hv]
  omega

end Distance

namespace Paths
open FluxBound

variable {L : ℕ} [NeZero L] {i : Site L} {r : ℕ} {X : Obs L} {p q : Cell L}

def far (p : Cell L) : Cell L :=
  p + (((L/2:ℕ) : ZMod L),((L/2:ℕ) : ZMod L))

omit [NeZero L] in
@[simp] theorem rad_self (p : Cell L) : rad p p = 0 := by simp [rad,ringDist]

omit [NeZero L] in
theorem rad_symm (p q : Cell L) : rad p q = rad q p := by
  simp only [rad,ringDist_symm p.1,ringDist_symm p.2]

theorem rad_triangle (p q t : Cell L) : rad p t ≤ rad p q + rad q t :=
  max_le ((ringDist_triangle _ q.1 _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((ringDist_triangle _ q.2 _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

omit [NeZero L] in
theorem rad_step (p : Cell L) (a : Bool) : rad p (p+step a) ≤ 1 := by
  have h (x : ZMod L) : ringDist x x = 0 := by simp [ringDist]
  cases a <;> simp [step,ex,ey,rad,h,ringDist_succ]

def Corner (i : Site L) (r : ℕ) (p : Cell L) : Prop :=
  r < ringDist i.1.1 p.1 ∧ r < ringDist i.1.2 p.2

theorem far_corner (hL : 2 ≤ L) (hr : r < L/2) (i : Site L) : Corner i r (far i.1) := by
  simp [Corner,far,ringDist_opposite hL,hr]

theorem local_z (h : Local i r X) (hp : r < rad i.1 p) : Commute (az p) X :=
  ((h (p,false) hp 2).mul_right (h (p,true) hp 2)).symm

theorem local_link (h : Local i r X) (a : Bool) (hp : r < rad i.1 p)
    (hq : r < rad i.1 (p+step a)) : Commute (link p a) X :=
  ((h (p,false) hp _).symm.mul_left (h (p+step a,true) hq _).symm).mul_left
    (local_z h hq)

theorem local_step (h : Local i r X) (g : Gauge L) (a : Bool) (hp : r < rad i.1 p)
    (hq : r < rad i.1 (p+step a)) :
    Commute (segment p (p+step a)) (sector g * X * sector g) := by
  have hc := path_sector (Path.single p a) g
  have hh := ((hc.mul_right (local_link h a hp hq)).mul_right hc).eq
  have hs := (path_sector (segment_path p (p+step a)) g).eq
  have hv : sg (g (p,a)) ≠ 0 := by cases g (p,a) <;> simp [sg]
  apply smul_right_injective (Obs L) hv
  dsimp only
  rw [← mul_assoc (link p a),← mul_assoc (link p a),link_sector,
    mul_assoc (sector g * X),← hc.eq,link_sector,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul] at hh
  rw [← mul_assoc,← mul_assoc,mul_assoc (sector g * X),← hs]
  exact hh

theorem local_row (h : Local i r X) (g : Gauge L) (a : Bool)
    (hp : ∀ n : ℕ, r < rad i.1 (p + lineCell L a n)) (n : ℕ) :
    Commute (segment p (p + lineCell L a n)) (sector g * X * sector g) := by
  induction n with
  | zero =>
    have he : lineCell L a 0 = 0 := by cases a <;> simp [lineCell]
    simp [he]
  | succ n ih =>
    have ht := hp (n+1)
    rw [line_succ,← add_assoc] at ht ⊢
    rw [← segment_mul p (p+lineCell L a n)]
    exact ih.mul_left (local_step h g a (hp n) ht)

theorem local_h (h : Local i r X) (g : Gauge L) (x y z : ZMod L)
    (hz : r < ringDist i.1.2 z) :
    Commute (segment (x,z) (y,z)) (sector g * X * sector g) := by
  have hh : ∀ n : ℕ, r < rad i.1 ((x,z) + lineCell L false n) := by
    intro n
    apply lt_of_lt_of_le hz
    simp [rad,lineCell]
  simpa [lineCell] using local_row h g false hh (y-x).val

theorem local_v (h : Local i r X) (g : Gauge L) (x y z : ZMod L)
    (hz : r < ringDist i.1.1 z) :
    Commute (segment (z,x) (z,y)) (sector g * X * sector g) := by
  have hh : ∀ n : ℕ, r < rad i.1 ((z,x) + lineCell L true n) := by
    intro n
    apply lt_of_lt_of_le hz
    simp [rad,lineCell]
  simpa [lineCell] using local_row h g true hh (y-x).val

theorem local_path (h : Local i r X) (g : Gauge L)
    (hp : Corner i r p) (hq : r < rad i.1 q) :
    Commute (segment p q) (sector g * X * sector g) := by
  obtain ⟨x,y⟩ := p
  obtain ⟨z,w⟩ := q
  rcases lt_max_iff.mp hq with hd|hd
  · rw [← segment_mul _ (z,y)]
    exact (local_h h g x z y hp.2).mul_left (local_v h g y w z hd)
  rw [← segment_mul _ (x,w)]
  exact (local_v h g y w x hp.1).mul_left (local_h h g x z w hd)

theorem outside (h : Local i r X) (g : Gauge L)
    (hp : Corner i r p) (u : Pin L) (hq : r < rad i.1 (Patch.cell u)) :
    Commute (star (leg (.inl p)) * leg u) (sector g * X * sector g) := by
  cases u with
  | inl q => exact local_path h g hp hq
  | inr q =>
    change Commute (star (stem p) * (Complex.I • (stem q * az q))) _
    rw [Matrix.mul_smul,← mul_assoc]
    have hc := az_sector q g
    exact ((local_path h g hp hq).mul_left
      ((hc.mul_right (local_z h hq)).mul_right hc)).smul_left _

end Paths
end Kitaev
