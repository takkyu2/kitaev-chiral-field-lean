module

public import Chiral.LastSegment

/-!
# Complete the residual interpolation without a perturbed gap hypothesis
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

variable {T : Cell L → Obs L}
open NormedSpace

theorem start_track (hh : Clear H g) (hp : Protected H D e a)
    (ha : 0 ≤ a) (hu : a ≤ 1/8) (he : 4*g ≤ e) (b c ε : ℝ) :
    Tracked H (H+D) 1 a b c ε 0 := by
  refine ⟨OneMemClass.one_mem _,?_,?_⟩
  · simp [hh.start hp ha hu he,dress]
  simp only [star_one,dress,one_mul,mul_one,add_sub_cancel_left,zero_mul,add_zero]
  exact Control.form hp.bound

theorem traverse {C : ℝ → Prop} (h : C 0) (hc : 0 < c) (hg : 0 < g) (he : 0 < ε)
    (step : ∀ t u, 0 ≤ t → t+u ≤ 1 → Fine b g ε c u → C t → C (t+u)) : C 1 := by
  obtain ⟨n,hn,hf⟩ := fine_mesh b hg he hc
  have hp (i : ℕ) (hi : i ≤ n) : C (i/n) := by
    induction i with
    | zero => simpa using h
    | succ i ih =>
      have hh : (↑(i+1):ℝ)/n = (i:ℝ)/n+1/n := by push_cast; ring
      have ht : (↑(i+1):ℝ)/n ≤ 1 := (div_le_iff₀ hn).mpr (by rw [one_mul]; exact_mod_cast hi)
      rw [hh] at ht ⊢
      exact step _ _ (by positivity) ht hf (ih (by omega))
  simpa only [div_self hn.ne'] using hp n le_rfl

theorem Segment.finish (h : Segment H (H+D) T F B k a b c g ε v m w)
    (hp : Protected H D e a) (he : 4*g ≤ e) :
    2*g ≤ spacing (H+D+∑ q, T q) ∧
    |spacing (H+D+∑ q, T q)-spacing H| ≤ 2*(a+b)*extent H+4*c := by
  have hc := h.budget.clear
  have h₀ : Carried H (H+D) T B k a b c g ε m w 0 := by
    rw [Carried,ramp,zero_smul,add_zero]
    exact ⟨1,start_track hc hp h.start (by linarith [h.total,h.relative]) he b c ε,Moves.start _ _ _ _⟩
  obtain ⟨U,ht,_⟩ := traverse (b := radiusBill (H+D) (∑ p, T p) g) h₀ h.error hc.pos h.budget.tol (fun _ _ h1 h2 => h.advance h1 h2)
  have hh := h.herm 1
  rw [ramp,one_smul] at ht hh
  have hl := ht.clear hc hh h.start h.total h.error.le h.relative h.scalar zero_le_one le_rfl
  have hh' := ht.control
  rw [one_mul,one_mul] at hh'
  have hb := hh'.compare hc.herm (dress_herm _ hh) hc.dim (add_nonneg h.start h.total)
    (by linarith [h.relative])
  simp only [spacing,E_dress (star_unit ht.unit)] at hb
  exact ⟨hl,hb.trans_eq (by ring)⟩

end FinalStep
end Kitaev
