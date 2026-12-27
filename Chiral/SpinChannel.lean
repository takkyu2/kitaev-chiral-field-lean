module

public import Chiral.SoftSpin
public import Chiral.ExpectBound

/-!
# Low columns and fourth order cancellation in spin variables
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter Bloch
open scoped MatrixOrder

open scoped Kronecker
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {p q : Cell L} {g k : Gauge L}
variable {s r n m j l w : ℕ} {x y κ t u a b c ε : ℝ}
variable {X Y P R T : Obs L} {G B E : Op (Pin L)}

theorem spin_fourth (hL : 2 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y) (hk : κ ≠ 0)
    (hp : Slice k x y κ P) (hn : P ≠ 0) (ht : 0 < t)
    (hs : s < L/2) (hX : Local (p,false) s X) {Q : (Pin L → ℂ) → Prop}
    (hb : Leading Q B b) (hr : Nuclear E c)
    (he : ∀ i j, j ∈ pins p s → (B+E) i j = masker (hardAt k x y κ t) i j)
    (ha : 0 ≤ a) (hc : Nodal (gamma leg) (plus P) (input k p X) Q a) :
    ‖centered k p P (hardAt k x y κ t) X‖ ≤
      4096*b^2*(b+c)^2*‖X‖ + 4*b^2*a + (128*b+64*c)*c*‖X‖ := by
  have hw : Selected (gamma leg) (Swap.grade (Space L)) (both (sector k)) (plus P)
      (hardAt k x y κ t) (pins p s) Q b c :=
    ⟨spin_fibre hL hl hx hy hk hp hn,hard_star (Chart.star_eval _ _) (star_one _),
      hard_symm _ transpose_one,vacuum_fixed hL hp ht,B,E,hb,hr,he⟩
  apply (centered_norm hL hl hp hn _ _ _).trans
  apply (hw.fourth_order (input_test hL hs hX k) hc ha).trans
  obtain ⟨h₁,h₂⟩ := hw.nn
  have hu := input_norm k p X
  gcongr

theorem spinTurn_unit (hh : star G = G) (hs : Gᵀ = G) :
    spinTurn G ∈ unitary _ := flow_unit (mix_star (copies (legs L)) hh hs) _

theorem spin_bound (hL : 2 ≤ L) (hl : Even L) (hp : Slice k x y κ P) (hn : P ≠ 0)
    (hh : star G = G) (hs : Gᵀ = G) (hR : ‖R‖ ≤ 1) (hz : sector k * R = R)
    (he : ‖star (spinTurn G) * couple R P - couple R P‖ ≤ a) (p : Cell L) (X : Obs L) :
    ‖star R * (process k p P G X - X) * R‖ ≤ 2*a*‖X‖ := by
  have ht := congrArg star hz
  rw [star_mul,(sector_proj k).isSelfAdjoint.star_eq] at ht
  have hv := expectation_bound hp.proj (hp.rank_one hL hl hn) (spinTurn_unit hh hs)
    hR he (input k p X)
  have hj : topLeft (input k p X) = compressAt k X := rfl
  rw [hj,mul_sub,sub_mul,compressAt,← mul_assoc (star R) _ (sector k),← mul_assoc (star R) (sector k),
    ht,mul_assoc _ (sector k) R,hz] at hv
  rw [mul_sub,sub_mul]
  have : 0 ≤ a := (norm_nonneg _).trans he
  exact hv.trans (mul_le_mul_of_nonneg_left (input_norm k p X) (by positivity))

theorem spin_low (hL : 2 ≤ L) (hl : Even L) (hp : Slice k x y κ P) (hn : P ≠ 0)
    (ht : 0 < t) (hR : ‖R‖ ≤ 1) (hz : sector k * R = R)
    (hr : u ≤ loopEnergy k x y κ + 4*t) (hy : exactH L x y κ * R = u • R)
    (p : Cell L) (X : Obs L) :
    star R * (process k p P (hardAt k x y κ t) X - X) * R = 0 := by
  have he := spin_bound hL hl hp hn (G := hardAt k x y κ t)
    (hard_star (Chart.star_eval _ _) (star_one _)) (hard_symm _ transpose_one) hR hz
    (a := 0) (by rw [energy_fixed hL hp ht hz hr hy,sub_self,norm_zero]) p X
  rwa [mul_zero,zero_mul,norm_le_zero_iff] at he

end Soft
end Kitaev
