module

public import Chiral.FieldTransport
public import Chiral.SpinFibre

/-!
# Oriented even two-point function of the physical vacuum
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Effective
open Filter Majorana Swap Paths FluxBound Matter Bloch Soft
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {g k : Gauge L} {x y κ : ℝ} {P U R : Obs L}
variable {D F : Frame (Space L)} {i j : Pin L} {p q : Cell L}

theorem slice_pair (hp : Slice g x y κ P) (hn : P ≠ 0) (hL : 2 ≤ L) (hl : Even L)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (i j : Pin L) :
    (2:ℂ)⁻¹ * mean P (star (leg j)*leg i) = (1-occupation (matrix g x y κ)) i j := by
  have hq := occupation_polar (matrix_star _ _ _ _) (matrix_skew _ _ _ _)
    (matrix_unit hl (hp.present hn).1 hx hy hk)
  have he := (clamp_support (sector_proj _) (form_sector _ _) (hp.counts hn)).2.2
  have hem := (Swap.empty_iff hq).mpr (Swap.plus_kill he)
  have hr := Swap.plus_state hp.proj (hp.rank_one hL hl hn)
  have hg := gamma_graded (legs L)
  have hm := hem.backward hq hg.gen hr (gamma leg j) i
  have hcar (k : Pin L) :
      mean (plus P) (gamma leg k * gamma leg j + gamma leg j * gamma leg k) =
        if k = j then 2 else 0 := by
    by_cases hne : k = j
    · subst k
      rw [(hg.gen j).sq,mean_add,mean_one hr,ite_eq_left rfl]
      norm_num
    rw [hg.skew k j hne,ite_eq_right hne]
    simp [mean]
  simp only [hcar,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hm
  have hval : mean (plus P) (gamma leg j * gamma leg i) =
      mean P (star (leg j) * leg i) := by
    simp [mean,gamma_prod,plus,fromBlocks_multiply,trace,Fintype.sum_sum_type]
  rw [← hval,hm]
  ring

end Effective
end Kitaev
