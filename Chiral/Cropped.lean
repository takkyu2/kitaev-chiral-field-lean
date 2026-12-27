module

public import Chiral.SoftSpin

/-!
# Two compact interior approximations to the same channel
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

def crop (p : Cell L) (r : ℕ) (B : Op (Pin L)) :=
  pad p r * hardCore B p r * pad p r

theorem crop_star (hb : star B = B) (p : Cell L) (r : ℕ) : star (crop p r B) = crop p r B := by
  rw [crop,hardCore,star_mul,star_mul,(pad_proj p r).isSelfAdjoint.star_eq,
    hard_star hb (pad_proj p r).isSelfAdjoint.star_eq,mul_assoc]

theorem crop_symm (B : Op (Pin L)) (p : Cell L) (r : ℕ) : (crop p r B)ᵀ = crop p r B := by
  rw [crop,hardCore,transpose_mul,transpose_mul,pad_symm,hard_symm _ (pad_symm _ _),mul_assoc]

theorem crop_travel (h : PolarTravel p r w a B) :
    Travel p r (4*w) (60*a) (crop p r B) (hard B 1) := by
  have hh := ((Travel.cut p r).mul h.upper_path).mul (Travel.cut p r)
  rw [one_mul,mul_one,zero_add,Nat.add_zero] at hh
  exact hh.mono (by linarith)

theorem rot_spinor {d : Type} [Fintype d] [DecidableEq d] {C D : Pin L → Op d}
    (h : Pair C D) (hg : star G = G) (hs : Gᵀ = G) (i : Pin L) :
    dress (rotate C D G) (spinor C D i) = row (spinor C D) (phaseRun G (Real.pi/2)) i := by
  have he := mix_flow_row h hg hs (Real.pi/2) 1 i
  rwa [show row (spinor C D) 1 i = spinor C D i by simp [Majorana.row,Matrix.one_apply,ite_smul],
    one_mul] at he

theorem local_turn {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    {C D : Pin L → Op d} {Y : Op d}
    (h : Pair C D) (ha : Travel p r w a G B)
    (hg : star G = G) (hs : Gᵀ = G) (hb : star B = B) (ht : Bᵀ = B)
    (hl : s+m*w ≤ r) (hm : 60 ≤ m) (hn : n ≤ m) (hx : Piece C D (pins p s) 0 Y) :
    ‖dress (rotate C D G) Y - dress (rotate C D B) Y‖ ≤
      (pins p s).card * (4*waveCost a m n)*‖Y‖ := by
  have he := ha.run hg hb (E := 1) (F := 1) norm_one.le norm_one.le hl
    (show |Real.pi/2| ≤ 2 from by rw [abs_of_pos (by positivity)]; linarith [Real.pi_lt_four]) hm hn
  rw [mul_one,mul_one,sub_self,mul_zero,norm_zero,mul_zero,add_zero] at he
  refine compare_even h (flow_unit (mix_star h hg hs) _) (flow_unit (mix_star h hb ht) _) ?_ ?_ hx
  · rw [rotate,flow_star (mix_star h hb ht)]
    exact ((mix_even _ _ _).exp _).mul ((mix_even _ _ _).exp _)
  intro i hi
  apply (spinor_dist h i (rotate C D G) (rotate C D B)).trans
  rw [rot_spinor h hg hs,rot_spinor h hb ht]
  let Z := phaseRun G (Real.pi/2) - phaseRun B (Real.pi/2)
  have hv := spinor_norm h (pad p s * Z) i
  rw [row_local _ _ ((mem_pins _).mp hi)] at hv
  have hu := hv.trans (mul_le_mul_of_nonneg_left he (by norm_num))
  simpa only [Z,Majorana.row,Matrix.sub_apply,sub_smul,Finset.sum_sub_distrib] using hu

def cropCost (p : Cell L) (s m n : ℕ) (a : ℝ) :=
  ((pins p s).card:ℝ) * (4*waveCost (60*a) m n)

theorem process_compare (hL : 2 ≤ L) (hl : Even L) (hp : Slice k x y κ P) (hn : P ≠ 0)
    (hX : Local (p,false) s X) (hs : s < L/2)
    (h : Travel p r w (60*a) G B) (hg : star G = G) (hG : Gᵀ = G)
    (hb : star B = B) (hB : Bᵀ = B)
    (hr : s+m*w ≤ r) (hm : 60 ≤ m) (hj : n ≤ m) :
    ‖process k p P G X - process k p P B X‖ ≤ cropCost p s m n a*‖X‖ := by
  rw [process,process,← map_sub,← map_sub]
  have ha := h.nn
  apply (Soft.top_norm _).trans
  apply (slice_norm (atom_plus hp.proj (hp.rank_one hL hl hn)) _).trans
  exact (local_turn (copies (legs L)) h hg hG hb hB hr hm hj (observe_piece hL hs hX k)).trans
    (mul_le_mul_of_nonneg_left (observe_bound k p X) (by unfold waveCost; positivity))

theorem cropped (hL : 2 ≤ L) (hl : Even L) (hp : Slice k x y κ P) (hn : P ≠ 0)
    (hX : Local (p,false) s X) (hs : s < L/2)
    (h : PolarTravel p r w a B) (hr : s+m*(4*w) ≤ r) (hm : 60 ≤ m) (hj : n ≤ m) :
    ‖centered k p P (crop p r B) X - centered k p P (hard B 1) X‖ ≤ cropCost p s m n a*‖X‖ := by
  rw [centered,centered,sub_sub_sub_cancel_right]
  exact process_compare hL hl hp hn hX hs (crop_travel h) (crop_star h.herm _ _) (crop_symm _ _ _)
    (hard_star h.herm (star_one _)) (hard_symm _ transpose_one) hr hm hj

theorem core_shift (hL : 2 ≤ L) (hl : Even L) (hp : Slice k x y κ P) (hn : P ≠ 0)
    (hX : Local (p,false) s X) (hs : s < L/2)
    (h : PolarTravel p r w a B) (hr : s+m*(4*w) ≤ r) (hm : 60 ≤ m) (hj : n ≤ m) :
    ‖process k p P (hardCore B p r) X - process k p P (hard B 1) X‖ ≤ cropCost p s m n a*‖X‖ := by
  have := h.pos.nn
  exact process_compare hL hl hp hn hX hs (h.upper_path.mono (by linarith : 20*a ≤ 60*a))
    (hard_star h.herm (pad_proj _ _).isSelfAdjoint.star_eq) (hard_symm _ (pad_symm _ _))
    (hard_star h.herm (star_one _)) (hard_symm _ transpose_one) hr hm hj

end Soft
end Kitaev
