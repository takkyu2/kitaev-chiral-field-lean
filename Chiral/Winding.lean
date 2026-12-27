module

public import Chiral.Dual
public import Chiral.Reference

/-!
# All four boundary conditions occur once in the dimer code
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
open FluxBound
variable {L : ℕ} [NeZero L]

theorem link_sector (g : Gauge L) (r : Cell L) (a : Bool) :
    link r a * sector g =
      sg (g (r,a)) • (segment r (r+step a) * sector g) := by
  have hs : loop r a * sector g = sg (g (r,a)) • sector g :=
    (loop_checks L).joint_left g (r,a)
  rw [← link_from_loop,mul_assoc (star (stem r)),((loop_path _ _).comm (stem_path _)).eq,
    ← mul_assoc,← segment,mul_assoc,hs,Matrix.mul_smul]

omit [NeZero L] in
theorem line_succ (a : Bool) (n : ℕ) :
    lineCell L a (n+1) = lineCell L a n + step a := by
  cases a <;> simp [lineCell,step,ex,ey]

theorem line_segment (a : Bool) (g : Gauge L) (n : ℕ) :
    lineOp L a n * sector g =
      (∏ t ∈ Finset.range n, sg (g (lineCell L a t,a))) •
        (segment 0 (lineCell L a n) * sector g) := by
  induction n with
  | zero =>
    have he : lineCell L a 0 = 0 := by cases a <;> simp [lineCell]
    simp [lineOp,he]
  | succ n ih =>
    have h : lineOp L a (n+1) = lineOp L a n * link (lineCell L a n) a := by
      rw [lineOp,List.range_succ,word_append,word_cons,word_nil,mul_one]
      rfl
    have hc := (path_sector (segment_path (lineCell L a n) (lineCell L a n+step a)) g).eq
    rw [h,mul_assoc,link_sector,Matrix.mul_smul,hc,← mul_assoc,ih,Matrix.smul_mul,
      mul_assoc _ (sector g),← hc,← mul_assoc,segment_mul,Finset.prod_range_succ,line_succ,
      smul_smul,mul_comm (sg _)]

theorem line_sector (a : Bool) (g : Gauge L) :
    lineOp L a L * sector g = wind g a • sector g := by
  have he : lineCell L a L = 0 := by cases a <;> simp [lineCell]
  rw [line_segment,he,segment_diag,one_mul]
  rfl

theorem total_trace (A : Obs L) :
    ∑ g, trace (A * sector g) = trace A := by
  rw [← trace_sum,← Finset.mul_sum,show ∑ g : Gauge L, sector g = 1 from (loop_checks L).joint_sum,
    mul_one]

omit [NeZero L] in
theorem wind_filter (g : Gauge L) (a b : Bool) :
    1 + sg b * wind g a = if wind g a = sg b then 2 else 0 := by
  rcases wind_sign g a with h|h <;> cases b <;> rw [h] <;> norm_num [sg]

def testWord (L : ℕ) [NeZero L] (b c : Bool) :=
  (1 + sg b • lineOp L false L) * (1 + sg c • lineOp L true L)

theorem test_sector (g : Gauge L) (b c : Bool) :
    testWord L b c * sector g =
      if wind g false = sg b ∧ wind g true = sg c then (4:ℂ) • sector g else 0 := by
  have he (a d : Bool) : (1 + sg d • lineOp L a L) * sector g =
      (if wind g a = sg d then (2:ℂ) else 0) • sector g := by
    rw [← wind_filter,add_smul,one_smul,add_mul,one_mul,Matrix.smul_mul,line_sector,smul_smul]
  rw [testWord,mul_assoc,he,Matrix.mul_smul,he,smul_smul]
  by_cases hb : wind g false = sg b <;> by_cases hc : wind g true = sg c <;>
    norm_num [hb,hc]

theorem test_code (hL : 2 ≤ L) (hl : Even L) (b c : Bool) :
    trace (code L * testWord L b c) = 4 := by
  rw [testWord,add_mul,one_mul,mul_add (sg b • lineOp L false L),mul_one,
    Matrix.smul_mul,Matrix.mul_smul]
  simp only [mul_add,Matrix.mul_smul,mul_one,trace_add,trace_smul,line_zero hL hl,
    lines_zero hL hl,code_trace hL hl,smul_zero,add_zero]

/-- The multiplicity of each pair of boundary signs in the dimer code is one. -/
theorem boundary_trace (hL : 2 ≤ L) (hl : Even L) (b c : Bool) :
    (∑ g : Gauge L, if wind g false = sg b ∧ wind g true = sg c then
      trace (code L * sector g) else 0) = 1 := by
  have hh := (total_trace _).trans (test_code hL hl b c)
  apply mul_left_cancel₀ (by norm_num : (4:ℂ) ≠ 0)
  conv_rhs => rw [mul_one,← hh]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [mul_assoc,test_sector]
  split <;> simp

theorem periodic_trace (hL : 2 ≤ L) (hl : Even L) :
    (∑ g : Gauge L, if periodic g then trace (code L * sector g) else 0) = 1 :=
  boundary_trace hL hl false false

theorem surviving_trace (hL : 2 ≤ L) (hl : Even L) :
    (∑ g : Gauge L, if nflux g = 0 ∧ ¬periodic g then trace (code L * sector g) else 0) = 3 := by
  have he (g : Gauge L) :
      (if nflux g = 0 ∧ ¬periodic g then trace (code L * sector g) else 0) =
      trace (code L * sector g) - (if periodic g then trace (code L * sector g) else 0) := by
    by_cases hp : periodic g
    · simp [hp]
    by_cases hg : nflux g = 0
    · simp [hg,hp]
    simp [hg,hp,charged_code hL hg]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,total_trace,code_trace hL hl,periodic_trace hL hl]
  norm_num

end Paths
end Kitaev
