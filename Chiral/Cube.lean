module

public import Chiral.Resolvent

/-!
# Third mixed differences without truncating the Hilbert space or the resolvents
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Response
section Algebra
variable {R : Type} [Ring R] {A B C D E F G N X Y Z : R}

theorem rectangle (hab : A - B = A * X * B) (hce : C - E = C * X * E)
    (hac : A - C = A * Y * C) (hbe : B - E = B * Y * E) :
    (A - B) - (C - E) = A * X * B * Y * E + A * Y * C * X * E := by
  calc
    _ = A * X * (B - E) + (A-C) * X * E := by rw [hab,hce]; noncomm_ring
    _ = _ := by rw [hbe,hac]; noncomm_ring

theorem step_three (X Y : R)
    (had : A - D = A * Z * D) (hbf : B - F = B * Z * F) (hen : E - N = E * Z * N) :
    A * X * B * Y * E - D * X * F * Y * N =
      A * X * B * Y * E * Z * N + A * X * B * Z * F * Y * N + A * Z * D * X * F * Y * N := by
  calc
    _ = A * X * B * Y * (E-N) + A * X * (B-F) * Y * N +
        (A-D) * X * F * Y * N := by noncomm_ring
    _ = _ := by rw [hen,hbf,had]; noncomm_ring

def six (A B C D E F G N X Y Z : R) :=
  (A * X * B * Y * E * Z * N + A * X * B * Z * F * Y * N + A * Z * D * X * F * Y * N) +
  (A * Y * C * X * E * Z * N + A * Y * C * Z * G * X * N + A * Z * D * Y * G * X * N)

theorem cube (hab : A - B = A * X * B) (hce : C - E = C * X * E)
    (hac : A - C = A * Y * C) (hbe : B - E = B * Y * E)
    (hdf : D - F = D * X * F) (hgn : G - N = G * X * N)
    (hdg : D - G = D * Y * G) (hfn : F - N = F * Y * N)
    (had : A - D = A * Z * D) (hbf : B - F = B * Z * F)
    (hcg : C - G = C * Z * G) (hen : E - N = E * Z * N) :
    ((A - B) - (C - E)) - ((D - F) - (G - N)) = six A B C D E F G N X Y Z := by
  rw [rectangle hab hce hac hbe,rectangle hdf hgn hdg hfn, add_sub_add_comm,
    step_three X Y had hbf hen,step_three Y X had hcg hen]
  rfl

end Algebra

section Scalar
variable {d : Type} [Fintype d] [DecidableEq d]

theorem six_smul (A B C D E F G N X Y Z : Op d) (x y z : ℂ) :
    six A B C D E F G N (x • X) (y • Y) (z • Z) =
      (x*y*z) • six A B C D E F G N X Y Z := by
  simp only [six,Matrix.mul_smul,Matrix.smul_mul,smul_smul,smul_add, mul_comm,
    mul_left_comm,mul_assoc]

end Scalar

variable {L : ℕ} [NeZero L] {w : ℂ} {K : Triple} {J κ : ℝ}

def corner (K : Triple) (J κ : ℝ) (w : ℂ) (L : ℕ) [NeZero L] (x y z : ℝ) :=
  green K J κ w L ![x,y,z]

def response (K : Triple) (J κ : ℝ) (w : ℂ) (L : ℕ) [NeZero L] (h : Triple) :=
  let g := corner K J κ w L
  let x := h 0
  let y := h 1
  let z := h 2
  six (g x y z) (g (-x) y z) (g x (-y) z) (g x y (-z))
    (g (-x) (-y) z) (g (-x) y (-z)) (g x (-y) (-z)) (g (-x) (-y) (-z))
    (component L 0) (component L 1) (component L 2)

theorem response_cont (hL : 2 ≤ L) (hw : w.im ≠ 0) (K : Triple) (J κ : ℝ) :
    Continuous (response K J κ w L) := by
  have hc := green_cont hL hw K J κ
  have ht {x y z : Triple → ℝ} (hx : Continuous x) (hy : Continuous y)
      (hz : Continuous z) : Continuous fun h => corner K J κ w L (x h) (y h) (z h) := by
    refine hc.comp (f := fun h => ![x h,y h,z h]) ?_
    rw [continuous_pi_iff]
    intro a
    fin_cases a
    · exact hx
    · exact hy
    · exact hz
  have hx := continuous_apply (A := fun _ : Axis => ℝ) (0 : Axis)
  have hy := continuous_apply (A := fun _ : Axis => ℝ) (1 : Axis)
  have hz := continuous_apply (A := fun _ : Axis => ℝ) (2 : Axis)
  have h₀ := ht hx hy hz
  have h₁ := ht hx.neg hy hz
  have h₂ := ht hx hy.neg hz
  have h₃ := ht hx hy hz.neg
  have h₄ := ht hx.neg hy.neg hz
  have h₅ := ht hx.neg hy hz.neg
  have h₆ := ht hx hy.neg hz.neg
  have h₇ := ht hx.neg hy.neg hz.neg
  have c (a : Axis) : Continuous (fun _ : Triple => component L a) := continuous_const
  have t1 :=
    (((((h₀.mul (c 0)).mul h₁).mul (c 1)).mul h₄).mul (c 2)).mul h₇
  have t2 :=
    (((((h₀.mul (c 0)).mul h₁).mul (c 2)).mul h₅).mul (c 1)).mul h₇
  have t3 :=
    (((((h₀.mul (c 2)).mul h₃).mul (c 0)).mul h₅).mul (c 1)).mul h₇
  have t4 :=
    (((((h₀.mul (c 1)).mul h₂).mul (c 0)).mul h₄).mul (c 2)).mul h₇
  have t5 :=
    (((((h₀.mul (c 1)).mul h₂).mul (c 2)).mul h₆).mul (c 0)).mul h₇
  have t6 :=
    (((((h₀.mul (c 2)).mul h₃).mul (c 1)).mul h₆).mul (c 0)).mul h₇
  exact ((t1.add t2).add t3).add ((t4.add t5).add t6)

theorem edge_diff (hL : 2 ≤ L) (hw : w.im ≠ 0) (K : Triple) (J κ : ℝ)
    (h k : Triple) (U : Obs L) (he : mag L h - mag L k = U) :
    green K J κ w L h - green K J κ w L k =
      green K J κ w L h * U * green K J κ w L k := by
  unfold green
  rw [Matrix.inv_sub_inv (iff_of_true (off_real (spinH_hermitian hL _ _ _ _) hw)
    (off_real (spinH_hermitian hL _ _ _ _) hw)),sub_sub_sub_cancel_right, spinH_field K J k,
    spinH_field K J h, sub_sub_sub_cancel_left,he]

theorem mag_xyz (L : ℕ) [NeZero L] (x y z : ℝ) :
    mag L ![x,y,z] =
      (x : ℂ) • component L 0 + (y : ℂ) • component L 1 + (z : ℂ) • component L 2 := by
  rw [mag, Fin.sum_univ_three]
  rfl

theorem diff_x (hL : 2 ≤ L) (hw : w.im ≠ 0) (K : Triple) (J κ x y z : ℝ) :
    let g := corner K J κ w L
    g x y z - g (-x) y z = g x y z * ((2 * (x : ℂ)) • component L 0) * g (-x) y z := by
  apply edge_diff hL hw
  simp only [mag_xyz, Complex.ofReal_neg, neg_smul, mul_smul, two_smul]
  abel

theorem diff_y (hL : 2 ≤ L) (hw : w.im ≠ 0) (K : Triple) (J κ x y z : ℝ) :
    let g := corner K J κ w L
    g x y z - g x (-y) z = g x y z * ((2 * (y : ℂ)) • component L 1) * g x (-y) z := by
  apply edge_diff hL hw
  simp only [mag_xyz, Complex.ofReal_neg, neg_smul, mul_smul, two_smul]
  abel

theorem diff_z (hL : 2 ≤ L) (hw : w.im ≠ 0) (K : Triple) (J κ x y z : ℝ) :
    let g := corner K J κ w L
    g x y z - g x y (-z) = g x y z * ((2 * (z : ℂ)) • component L 2) * g x y (-z) := by
  apply edge_diff hL hw
  simp only [mag_xyz, Complex.ofReal_neg, neg_smul, mul_smul, two_smul]
  abel

theorem mixed (hL : 2 ≤ L) (hw : w.im ≠ 0) (K : Triple) (J κ x y z : ℝ) :
    let g := corner K J κ w L
    ((g x y z - g (-x) y z) - (g x (-y) z - g (-x) (-y) z)) -
      ((g x y (-z) - g (-x) y (-z)) - (g x (-y) (-z) - g (-x) (-y) (-z))) =
      (8 * x * y * z : ℂ) • response K J κ w L ![x,y,z] := by
  have dx := diff_x hL hw K J κ
  have dy := diff_y hL hw K J κ
  have dz := diff_z hL hw K J κ
  have h := cube (dx x y z) (dx x (-y) z) (dy x y z) (dy (-x) y z)
    (dx x y (-z)) (dx x (-y) (-z)) (dy x y (-z)) (dy (-x) y (-z))
    (dz x y z) (dz (-x) y z) (dz x (-y) z) (dz (-x) (-y) z)
  rw [six_smul, show 2 * (x : ℂ) * (2*y) * (2*z) = 8 * x * y * z by ring] at h
  exact h

theorem cut_cube (hL : 2 ≤ L) (hl : Even L) (hw : w.im ≠ 0) (K : Triple) (J κ x y z : ℝ) :
    let g := corner K J κ w L
    let P := flat L
    P * (g x y z - g (-x) (-y) (-z)) * P =
      (2 * x * y * z : ℂ) • (P * response K J κ w L ![x,y,z] * P) := by
  let g := corner K J κ w L
  let R (x y z : ℝ) := flat L * g x y z * flat L
  have rot (a : Axis) (x y z : ℝ) := rotate_green hL hl hw K J κ ![x,y,z] a
  have r₀ (x y z : ℝ) : R x (-y) (-z) = R x y z := by
    have he : flip 0 ![x,y,z] = ![x,-y,-z] := by funext i; fin_cases i <;> simp [flip]
    simpa only [he,R,g,corner] using rot 0 x y z
  have r₁ (x y z : ℝ) : R (-x) y (-z) = R x y z := by
    have he : flip 1 ![x,y,z] = ![-x,y,-z] := by funext i; fin_cases i <;> simp [flip]
    simpa only [he,R,g,corner] using rot 1 x y z
  have r₂ (x y z : ℝ) : R (-x) (-y) z = R x y z := by
    have he : flip 2 ![x,y,z] = ![-x,-y,z] := by funext i; fin_cases i <;> simp [flip]
    simpa only [he,R,g,corner] using rot 2 x y z
  have e₀ : R (-x) y z = R (-x) (-y) (-z) := by simpa using r₀ (-x) (-y) (-z)
  have e₁ : R x (-y) z = R (-x) (-y) (-z) := by simpa using r₁ (-x) (-y) (-z)
  have e₂ : R x y (-z) = R (-x) (-y) (-z) := by simpa using r₂ (-x) (-y) (-z)
  have hh := congrArg (fun T => flat L * T * flat L) (mixed hL hw K J κ x y z)
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul] at hh
  change ((R x y z - R (-x) y z) - (R x (-y) z - R (-x) (-y) z)) -
    ((R x y (-z) - R (-x) y (-z)) - (R x (-y) (-z) - R (-x) (-y) (-z))) = _ at hh
  rw [e₀,e₁,e₂,r₂ x y z,r₁ x y z,r₀ x y z] at hh
  rw [show (8 * x * y * z : ℂ) = 4 * (2*x*y*z) by ring, mul_smul] at hh
  apply smul_right_injective (M := Obs L) (show (4 : ℂ) ≠ 0 by norm_num)
  dsimp only
  rw [← hh,mul_sub,sub_mul]
  change (4 : ℂ) • (R x y z - R (-x) (-y) (-z)) = _
  module

theorem odd_exact (hL : 2 ≤ L) (hl : Even L) (hw : w.im ≠ 0)
    (K : Triple) (J κ : ℝ) (h : Triple) :
    let g := green K J κ w L
    let P := flat L
    P * (g h - g (-h)) * P =
      (2 * h 0 * h 1 * h 2 : ℂ) • (P * response K J κ w L h * P) := by
  have hh := cut_cube hL hl hw K J κ (h 0) (h 1) (h 2)
  have e : ![h 0,h 1,h 2] = h := by funext i; fin_cases i <;> rfl
  have f : ![-h 0,-h 1,-h 2] = -h := by funext i; fin_cases i <;> rfl
  simpa only [corner,e,f] using hh

theorem combined_odd (hL : 2 ≤ L) (hl : Even L) (hw : w.im ≠ 0)
    (K : Triple) (J κ : ℝ) (h : Triple) :
    let g := green K J κ w L
    let P := flat L
    let R := green K J (-κ) w L (-h)
    P * (g h - R) * P =
      (2 * h 0 * h 1 * h 2 : ℂ) • (P * response K J κ w L h * P) +
      (2 * κ : ℂ) • (P * (g (-h) * chirality L * R) * P) := by
  let g := green K J κ w L
  let R := green K J (-κ) w L (-h)
  have hd : g (-h) - R = (2 * (κ : ℂ)) • (g (-h) * chirality L * R) := by
    unfold g R green
    rw [Matrix.inv_sub_inv (iff_of_true (off_real (spinH_hermitian hL _ _ _ _) hw)
      (off_real (spinH_hermitian hL _ _ _ _) hw)),sub_sub_sub_cancel_right]
    have e : spinH K J (-h) (-κ) L - spinH K J (-h) κ L =
        (2 * (κ : ℂ)) • chirality L := by
      rw [spinH,spinH,Complex.ofReal_neg,neg_smul,mul_smul,two_smul]
      abel
    rw [e, Matrix.mul_smul, Matrix.smul_mul]
  change flat L * (g h - R) * flat L = _
  rw [show g h - R = (g h - g (-h)) + (g (-h) - R) by abel, mul_add, add_mul, odd_exact hL hl hw,
    hd, Matrix.mul_smul, Matrix.smul_mul]

end Response
end Kitaev
