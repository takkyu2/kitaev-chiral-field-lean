module

public import Chiral.LastGap

/-!
# Build the interpolation estimates from the previous cone and two explicit scale steps
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace FinalStep
open Paths Shell Frequency Iteration Thermal
open scoped MatrixOrder

open Scale
variable {L : ℕ} [NeZero L] {p q : Cell L} {B N n j k l s : ℕ}
variable {H K D A X Y P Q R U V : Obs L} {F G : Frame (Space L)}
variable {a b c e f g m r t u v w ε δ : ℝ}

variable {T : Cell L → Obs L} {M : ℕ}

theorem ramp_small (hv : 0 ≤ v) (hh : v ≤ M) (ht : 0 ≤ t) (hu : t ≤ 1)
    (he : ∀ p, Envelope p l (T p) w v) (hl : n ≤ l) :
    Scale.Small M n (t • ∑ p, T p) (2*w) := by
  refine ⟨fun p => t • T p,Finset.smul_sum,fun p => ?_⟩
  change Envelope p n (t • T p) _ _
  rw [← Complex.coe_smul]
  have hx := ((he p).sharpen hv hl).smul (t:ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg ht] at hx
  exact hx.mono hv (mul_le_of_le_one_left (by have := (he p).nn; positivity) hu) hh

theorem final_cone (hk : K.IsHermitian) (hh : ∀ p, (T p).IsHermitian)
    (ht : Timed K l u e) (he : ∀ p, Envelope p l (T p) w u)
    (h₁ : SpaceStep l k u e g r m M) (h₂ : 8*(m*M) ≤ v) (hM : 0 < M)
    (h₃ : u ≤ M) (h₄ : M^2*(m*(2*w)) ≤ g)
    (hn : n+4+6+k+8 ≤ l) (hn' : 1 ≤ n) (h : 0 ≤ t) (h' : t ≤ 1) :
    Timed (ramp K T t) n v g :=
  h₁.move hk ht hn hn' hM ((sum_herm hh).smul (star_trivial t))
    (ramp_small h₁.nonneg h₃ h h' he (by omega)) h₄ h₂

def lastOrder (k : ℕ) := order k+6+k+8

theorem segment_ready {v' : ℝ} (hk : K.IsHermitian) (hh : ∀ p, (T p).IsHermitian)
    (ht : Timed K l u e) (he : ∀ p, Envelope p l (T p) w u)
    (h₁ : SpaceStep l k u e g r m M) (h₂ : 8*(m*M) ≤ v) (hM : 0 < M)
    (h₃ : u ≤ M) (h₄ : M^2*(m*(2*w)) ≤ g)
    (hn : lastOrder k+4+6+k+8 ≤ l)
    (hs : SpaceStep (lastOrder k) k v g g 1 m B)
    (hb : (M:ℝ) ≤ B) (hw : B^2*(m*(2*w)/g) ≤ 1) (hr : TailStep 12 k B m v')
    (hl : LocalControl H F g (m*(m*(2*w))) b c ε v')
    (ha : 0 ≤ a) (h₀ : 0 ≤ b) (hc : 0 < c) (hu : a+b ≤ 1/8) (hg : 2*c ≤ g) :
    Segment H K T F B k a b c g ε v' m (2*w) := by
  have hq := h₃.trans hb
  have ht' (t) (h : 0 ≤ t) (h' : t ≤ 1) := final_cone hk hh ht he h₁ h₂ hM h₃ h₄ hn
    (by unfold lastOrder; omega) h h'
  have hv (t : ℝ) : (ramp K T t).IsHermitian :=
    hk.add ((sum_herm hh).smul (star_trivial t))
  unfold lastOrder order at hn
  exact ⟨hl,hh,fun p => ((he p).sharpen h₁.nonneg (by omega)).mono h₁.nonneg le_rfl hq,
    fun p => ((he p).sharpen h₁.nonneg (by unfold order; omega)).mono h₁.nonneg le_rfl hq,
    hk,hr,hw,fun t ht hu => hs.ready (hv t) (ht' t ht hu) (by unfold lastOrder order; omega),
    fun t ht hu => hs.ready (hv t) (ht' t ht hu) le_rfl,ha,h₀,hc,hu,hg⟩

end FinalStep
end Kitaev
