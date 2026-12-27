module

public import Chiral.SilentPattern

/-!
# Real period-three probe coordinates for the two Dirac phases
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

def root : ℂ := Bloch.node 1 1

theorem root_phase : root * star root = 1 :=
  scalar_phase _ (norm_node near_one near_one)

theorem root_sum : 1+root+star root = 0 := by
  simpa [Bloch.f,root] using node_zero near_one near_one

theorem root_sq : root*root = star root := by
  linear_combination (root-1)*root_sum - root_phase

theorem star_root_sq : star root*star root = root := by
  linear_combination (star root-1)*root_sum - root_phase

def hue (s : ZMod 3) := root * (Wick.tone false s:ℂ)+star root*(Wick.tone true s:ℂ)

theorem hue_zero : hue 0 = 1 := by
  simp [hue,Wick.tone,-RCLike.star_def,-Complex.star_def]
  linear_combination -root_sum

theorem hue_step (s : ZMod 3) : hue (s+1) = hue s * root ∧ hue (s-1) = hue s * star root := by
  have h₁ : hue 1 = root := by simp [hue,Wick.tone,show (1:ZMod 3) ≠ -1 by decide]
  have h₂ : hue (-1) = star root := by simp [hue,Wick.tone,show (-1:ZMod 3) ≠ 1 by decide]
  have h : s = 0 ∨ s = 1 ∨ s = -1 := (by decide : ∀ t : ZMod 3, t=0 ∨ t=1 ∨ t= -1) s
  rcases h with rfl|rfl|rfl <;> simp [show (1:ZMod 3)+1 = -1 by decide,
    show (-1:ZMod 3)-1 = 1 by decide,hue_zero,h₁,h₂,-RCLike.star_def,-Complex.star_def,root_phase,root_sq,star_root_sq,
    show star root * root = 1 by rw [mul_comm,root_phase]]

omit [NeZero L] in
theorem true_color (u : Dye L) (o : Tile) :
    tone 1 1 true o = hue (paint u (delta L o)) := by
  apply whole_plane (fun p => tone 1 1 true p = hue (paint u (delta L p))) _ _ o
  · simp [tone_zero,paint,delta,hue_zero]
  intro p b
  have hp : root ≠ 0 := norm_ne_zero_iff.mp ((norm_node near_one near_one).trans_ne one_ne_zero)
  rw [tone_add near_one near_one,delta_add,delta_shift,paint_add,paint_offset]
  cases b
  · rw [show axis false = 0 from rfl,(true_tones near_one near_one).1]
    change _ * root = hue (_+1) ↔ _
    rw [(hue_step _).1]
    exact ⟨mul_right_cancel₀ hp,fun h => by rw [h]⟩
  rw [show axis true = 1 from rfl,(true_tones near_one near_one).2.1]
  change _ * star root = hue (_ + -1) ↔ _
  rw [← sub_eq_add_neg,(hue_step _).2]
  exact ⟨mul_right_cancel₀ (star_ne_zero.mpr hp),fun h => by rw [h]⟩

omit [NeZero L] in
theorem false_color (u : Dye L) (o : Tile) :
    tone 1 1 false o = star (hue (paint u (delta L o))) := by
  rw [← true_color u,tone_star]; rfl

theorem phase_thread (hl : Even L) (hg : nflux g = 0) (hp : periodic g) (o : Tile) :
    phaseFix g (delta L o) = phaseFix g 0 * thread g 0 o := by
  apply whole_plane (fun p => phaseFix g (delta L p) = phaseFix g 0 * thread g 0 p) _ _ o
  · simp [delta,thread_zero]; rfl
  intro p b
  have ht : phaseFix g (delta L p+step b) = phaseFix g (delta L p)*sg (g (delta L p,b)) := by
    rw [← phase_next hl hg hp,← mul_assoc,phase_sq hp,one_mul]
  rw [delta_add,delta_shift,show offset L (axis b) = step b by cases b <;> rfl,
    ht,thread_step hl hg,zero_add,← mul_assoc]
  have hn : sg (g (delta L p,b)) ≠ 0 := by cases g (delta L p,b) <;> simp [sg]
  exact ⟨mul_right_cancel₀ hn,fun h => by rw [h]⟩

end PlaneSpin
end Kitaev
