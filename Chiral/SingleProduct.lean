module

public import Chiral.Length
public import Chiral.FilterProfile

/-!
# Multiplication and change of center for single envelopes
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Paths Frequency
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

open Propagation Scale
variable {s : ℕ} {c e : ℝ}

theorem _root_.Kitaev.Scale.Envelope.mul (hx : Envelope p n X u w) (hy : Envelope p n Y v w)
    (_hw : 0 ≤ w) : Envelope p n (X*Y) (4*u*v) w := by
  have hu := hx.nn
  have hv := hy.nn
  refine ⟨(Coupled.bounded_mul hx.norm hy.norm).trans (by nlinarith),fun r => ?_⟩
  let i : Site L := (p,false)
  obtain ⟨hl,_,hn,_⟩ := cut_spec i r X
  have ht := (cut_spec i r Y).1
  have he : X*Y - Propagation.cut i r X * Propagation.cut i r Y =
      loss i r X * Y + Propagation.cut i r X * loss i r Y := by
    change _ = (X-Propagation.cut i r X)*Y + Propagation.cut i r X*(Y-Propagation.cut i r Y)
    rw [sub_mul,mul_sub]; abel
  have hs := loss_app (hl.mul ht) (X*Y)
  rw [he] at hs
  have hh := hs.trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (Coupled.bounded_mul le_rfl hy.norm)
      (Coupled.bounded_mul (hn.trans hx.norm) le_rfl))) (by norm_num))
  apply (mul_le_mul_of_nonneg_right hh (by positivity)).trans
  rw [mul_assoc,add_mul,mul_right_comm ‖loss i r X‖ v,mul_assoc u]
  apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (hx.tail r) hv)
    (mul_le_mul_of_nonneg_left (hy.tail r) hu)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  ring

theorem _root_.Kitaev.Scale.Envelope.comm (hx : Envelope p n X u w) (hy : Envelope p n Y v w)
    (hw : 0 ≤ w) : Envelope p n (bracket X Y) (8*u*v) w := by
  unfold bracket
  convert (hx.mul hy hw).sub (hy.mul hx hw) using 1
  ring

theorem _root_.Kitaev.Scale.Envelope.real (hx : Envelope p n X u w) (d : ℝ) :
    Envelope p n (d • X) (|d| * u) w := by
  simpa only [Complex.coe_smul,Complex.norm_real,Real.norm_eq_abs] using hx.smul d

theorem _root_.Kitaev.Scale.Envelope.neg (hx : Envelope p n X u w) :
    Envelope p n (-X) u w := by
  simpa using hx.real (-1)

theorem profile_one {F : ℕ → ℝ} (hx : Profile i X F) (n : ℕ) :
    Envelope i.1 n X (F n) 1 := by
  exact ⟨(hx n).1,fun r => by rw [one_pow,mul_one]; exact (hx n).2 r⟩

theorem fixed_piece (hx : Piece i s X d) (n : ℕ) :
    Envelope i.1 n X (2*d*((s:ℝ)+1)^n) 1 := by
  have hd := hx.nonneg
  refine .ball (s := s) hx.loc zero_le_one ?_ ?_
  · apply hx.size.trans
    exact (show d ≤ 2*d by linarith).trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by simp)))
  rw [one_pow,mul_one]
  gcongr <;> first | exact hx.size | linarith

end PlaneSpin
end Kitaev
