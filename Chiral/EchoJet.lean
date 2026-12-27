module

public import Chiral.EchoProcess

/-!
# The local response as a bounded probe with sublattice time reversal
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency
open scoped MatrixOrder

open Topology
variable {x y u v C D : ℝ} {z w : ℂ} {m n : ℕ}
variable {A B X Y : Family} {F G : Probe x y}


def sensor (i j : Strip) (c : ℂ) : Probe x y := fun s =>
  { toFun := fun X => c * s.jet i j X
    map_add' := fun X Y => by rw [s.jet_add,mul_add]
    map_smul' := fun z X => by rw [s.jet_smul,RingHom.id_apply,smul_eq_mul,mul_left_comm] }

theorem sensor_light (i j : Strip) (c : ℂ) : Light (sensor (x := x) (y := y) i j c) := by
  refine ⟨‖c‖*4,by positivity,fun s X => ?_⟩
  change ‖c * s.jet i j X‖ ≤ _
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (s.jet_le i j X) (norm_nonneg _)

theorem sensor_pair (hx : Near x) (hy : Near y) (i j : Strip) :
    Paired (sensor (x := x) (y := y) i j 1) (sensor i j (parity i j)) := by
  refine ⟨sensor_light _ _ _,sensor_light _ _ _,fun l => ?_⟩
  obtain ⟨z,hz,he⟩ := jet_limit hx hy i j l
  unfold read
  simp only [sensor,LinearMap.coe_mk,AddHom.coe_mk,one_mul,mirror,Pi.smul_apply,word,Sample.jet_smul]
  refine ⟨z,hz,?_⟩
  rw [he,mul_comm _ (parity _ _),mul_assoc]
  exact tendsto_const_nhds.mul (tendsto_const_nhds.mul hz)

theorem Echo.jet (hx : Near x) (hy : Near y) (h : Echo A (z • A)) (i j : Strip) :
    PhaseLimit (plane x y) (z*parity i j) (fun s => s.jet i j (A s.t)) := by
  obtain ⟨w,hw,he⟩ := h.seen (sensor_pair hx hy i j)
  unfold read at hw he
  simp only [sensor,LinearMap.coe_mk,AddHom.coe_mk,one_mul,Pi.smul_apply,Sample.jet_smul] at hw he
  refine ⟨w,hw,plane_unique hx hy he ?_⟩
  rw [mul_comm z,mul_assoc]
  exact tendsto_const_nhds.mul (tendsto_const_nhds.mul hw)

theorem Seen.approx (ha : ∀ ε : ℝ, 0 < ε → ∃ X Y, Seen X Y ∧
    ∀ᶠ t in large, ‖A t-X t‖ ≤ ε ∧ ‖B t-Y t‖ ≤ ε) : Seen A B := by
  intro x y F G hp
  obtain ⟨c,hc,hf⟩ := hp.left
  obtain ⟨d,hd,hg⟩ := hp.right
  apply Twin.approx
  intro ε he
  let δ := ε / (1+c+d)
  have hh : 0 < δ := by unfold δ; positivity
  obtain ⟨X,Y,hk,ht⟩ := ha δ hh
  have ht' : (1+c+d)*δ = ε := mul_div_cancel₀ _ (by positivity)
  refine ⟨_,_,hk hp,?_,?_⟩
  · filter_upwards [inherit_size ht] with s hs
    rw [read,read,← map_sub]
    exact (hf s _).trans ((mul_le_mul_of_nonneg_left hs.1 hc).trans (by nlinarith))
  filter_upwards [inherit_size ht] with s hs
  rw [read,read,← map_sub]
  exact (hg s _).trans ((mul_le_mul_of_nonneg_left hs.2 hd).trans (by nlinarith))

end PlaneSpin
end Kitaev
