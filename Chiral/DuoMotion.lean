module

public import Chiral.DuoBall

/-!
# Volume independence of microscopic Heisenberg evolution
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter PlaneSpin Frequency Paths Propagation Scale
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {x y κ a b c r u v e ε : ℝ} {p q : Tile} {i : Strip}
variable {d : Duo} {A B X Y : Items d} {F : Tests d}
variable {L : ℕ} [NeZero L] {k s m : ℕ}
variable {G : Terms d} {g : ℝ}

theorem radius_choice (a : ℝ) (he : 0 < ε) : ∃ k : ℕ, a / ((k:ℝ)+1) ≤ ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (a/ε)
  refine ⟨k,(div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith [(div_lt_iff₀ he).mp hk]

def sweep (A : Items d) : Maps d := fun n z =>
  { toFun := flow (A n z) 1
    map_add' := fun _ _ => flow_add _ _ _ _
    map_smul' := fun _ _ => by
      simp only [Frequency.flow,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply] }

theorem Compatible.rotate (h : Compatible G)
    (hb : ∀ n z q, Envelope q 11 (G n z q) b 1)
    (hs : ∀ n z q, star (G n z q) = -G n z q) (ha : Matches A) :
    Matches (d := d) (fun n z => flow (total G n z) 1 (A n z)) := by
  have ht (n z) : star (total G n z) = -total G n z := by
    simp only [total,star_sum,hs,Finset.sum_neg_distrib]
  have hm : Moderate (sweep (total G)) :=
    ⟨1,zero_le_one,fun n z X => (flow_norm (ht n z) _ _).trans_le (one_mul _).symm.le⟩
  apply ha.acts hm
  intro l
  apply approximate ⟨1,zero_le_one,fun n z =>
    (flow_norm (ht n z) _ _).trans_le (PlaneSpin.norm_word l (d.t n z))⟩
  intro ε he
  obtain ⟨k,hk⟩ := radius_choice (outerBill (wordBill l * Real.exp (rowPrice 5*b)) b) he
  have hu := h.near (fun n z q => (hb n z q).norm) k
  have hv (n z) : star (nearby G k n z) = -nearby G k n z := by
    simp only [nearby,star_sum,hs,Finset.sum_neg_distrib]
  refine ⟨_,rotation_match (letters_match d l) hu hv,Eventually.of_forall fun n z => ?_⟩
  exact (split_cost (hb n z) (hs n z) (word_watch (d.t n z) l) le_rfl
    (T := Propagation.cells (d.t n z).center k)
    (r := k) (fun q hq => (lt_of_not_ge (mt cells_mem.mpr hq)).le)).trans hk

def Actions (G : Terms d) (a : ℝ) :=
  ∀ n z q, (G n z q).IsHermitian ∧ Piece (q,false) 1 (G n z q) a

theorem Actions.herm (h : Actions G a) (n z) : (total G n z).IsHermitian := by
  unfold total IsHermitian
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl (fun p _ => (h n z p).1.eq)

theorem Compatible.motion (h : Compatible G) (hc : Actions G a) (ha : Matches A) (u : ℝ) :
    Matches (d := d) (fun n z => evolve (total G n z) u (A n z)) := by
  let W : Terms d := fun n z q => u • ((-Complex.I) • G n z q)
  have hw : Compatible W := fun p => ((h p).smul (-Complex.I)).rsmul u
  have hb (n z q) : Envelope q 11 (W n z q) (|u| * (2*a)) 1 := by
    have hh := (hc n z q).2
    have he := (Envelope.of_ball (n := 11) hh.loc (v := 1) (by norm_num) hh.size).smul
      (-Complex.I)
    simp only [norm_neg,Complex.norm_I,one_mul] at he
    simp only [W,← Complex.coe_smul]
    simpa only [Complex.norm_real,Real.norm_eq_abs] using he.smul (u:ℂ)
  have hs (n z q) : star (W n z q) = -W n z q := by
    unfold W
    rw [star_smul,star_trivial u,skew_time (hc n z q).1,smul_neg]
  have he : (fun n z => evolve (total G n z) u (A n z)) =
      (fun n z => flow (total W n z) 1 (A n z)) := by
    funext n z
    simp only [evolve,flow,total,W,Finset.smul_sum,smul_neg,one_smul]
  rw [he]
  exact hw.rotate hb hs ha

end SpinLimit
end Kitaev
