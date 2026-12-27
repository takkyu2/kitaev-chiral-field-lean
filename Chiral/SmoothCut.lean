module

public import Chiral.Multiplier

/-!
# A smooth frequency cutoff and the exact commutator equation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Frequency
open Paths Bloch Patch FluxBound Matter Coupled
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {A U V X Y P : Op d} {B : Frame d} {s t : ℝ}

def peak : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
def low (g z : ℝ) := peak (z/g)
def weight (g z : ℝ) := (low g z - 1)/z

theorem low_one {g z : ℝ} (hg : 0 < g) (hz : |z| ≤ g/2) : low g z = 1 := by
  apply peak.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_div,abs_of_pos hg,div_le_iff₀ hg]
  change |z| ≤ 1/2*g
  linarith

theorem low_zero {g z : ℝ} (hg : 0 < g) (hz : g ≤ |z|) : low g z = 0 := by
  apply peak.zero_of_le_dist
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hg,le_div_iff₀ hg]
  exact le_trans (one_mul g).le hz

theorem low_neg (g z : ℝ) : low g (-z) = low g z := by rw [low,low,neg_div,peak.neg]

theorem weight_neg (g z : ℝ) : weight g (-z) = -(weight g z) := by
  rw [weight,weight,low_neg,div_neg]

theorem recover (g z : ℝ) : 1 + z * weight g z = low g z := by
  by_cases hz : z = 0
  · have ht : low g 0 = 1 := peak.one_of_mem_closedBall (by
      rw [zero_div]; exact Metric.mem_closedBall_self peak.rIn_pos.le)
    rw [hz,zero_mul,add_zero,ht]
  rw [weight,mul_div_cancel₀ _ hz,add_sub_cancel]

def bracket (X Y : Op d) := X*Y - Y*X

def channel (A : Op d) (B : Frame d) (g : ℝ) (V : Op d) := act A B (low g) V
def generator (A : Op d) (B : Frame d) (g : ℝ) (V : Op d) := act A B (weight g) V

theorem reverse_act (A : Op d) (B : Frame d) (f : ℝ → ℝ) (hv : V.IsHermitian) :
    star (act A B f V) = act A B (fun x => f (-x)) V := by
  have hp (i) : star (pure (B i)) = pure (B i) := pure_hermitian _
  simp only [act,star_sum,star_smul,star_mul,hp,show star V = V from hv,star_trivial,neg_sub,mul_assoc]
  rw [Finset.sum_comm]

theorem channel_herm (A : Op d) (B : Frame d) (g : ℝ) (hv : V.IsHermitian) :
    (channel A B g V).IsHermitian := by
  change star _ = _
  simp only [channel,reverse_act _ _ _ hv,low_neg]

theorem generator_skew (A : Op d) (B : Frame d) (g : ℝ) (hv : V.IsHermitian) :
    star (generator A B g V) = -generator A B g V := by
  rw [generator,reverse_act _ _ _ hv]
  simp only [weight_neg,act,neg_smul,Finset.sum_neg_distrib]

omit [DecidableEq d] in
theorem bracket_at (hx : X * A = s • X) (hy : A * Y = t • Y) (U : Op d) :
    X * bracket A U * Y = (s-t) • (X * U * Y) := by
  rw [bracket,mul_sub,sub_mul,← mul_assoc X A,hx,Matrix.smul_mul,Matrix.smul_mul,
    ← mul_assoc X U,mul_assoc _ A,hy,Matrix.mul_smul,sub_smul]

theorem commutator_equation (ha : A.IsHermitian) (hb : Diagonalizes A B) (g : ℝ) (V : Op d) :
    V + bracket A (generator A B g V) = channel A B g V := by
  apply by_blocks B
  intro i j
  have hx := block_r ha hb i
  have hy := block_l hb j
  rw [mul_add,add_mul,bracket_at hx hy,generator,channel,sandwich ha hb hx hy,
    sandwich ha hb hx hy,smul_smul,← recover g _,add_smul,one_smul]

end Frequency
end Kitaev
