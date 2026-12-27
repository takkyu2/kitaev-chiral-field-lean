module

public import Chiral.CleanFaces

/-!
# All clean nonzero sectors are locally equivalent by exterior Pauli rotations
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p q : Cell L} {g k : Gauge L} {T X : Obs L} {r s : ℕ}

theorem Away.fixes (h : Away p r T) (hx : Local (p,false) r X) : dress T X = X := by
  rw [dress,← (h.inside X hx).eq,mul_assoc,h.unit.2,mul_one]

theorem sector_unique (hn : sector g ≠ 0) (he : sector g = sector k) : g = k := by
  by_contra hh
  have hz : sector g * sector k = 0 := (loop_checks L).joint_orthogonal hh
  rw [← he,(sector_proj g).isIdempotentElem.eq] at hz
  exact hn hz

theorem to_live (hL : 2 ≤ L) (hl : Even L) (hr : r < L/2)
    (hc : clear p r g) (hn : sector g ≠ 0) (hk : Live k) :
    ∃ T, ∃ h : Away p r T, h.change g = k := by
  have hp := far_corner hL hr (p,false)
  obtain ⟨T,ht,he⟩ := repair hp hc
  have hh := ht.repaired hL hl hn he
  let m := switches (ht.change g) k
  have hu := seam_spec hL hl (far p) m
  have hv := (Away.twist hL hl hp m).mul ht
  refine ⟨_,hv,sector_unique (hv.ne hn) ?_⟩
  rw [← hv.on_sector,dress_chain,ht.on_sector,hu.on_sector,takes_to hL hl hh hk hu]

theorem far_step (a : Bool) (hq : r+1 < rad p q) : r < rad p (q+step a) := by
  have hh := rad_triangle p (q+step a) q
  rw [rad_symm (q+step a) q] at hh
  have := rad_step q a
  omega

theorem local_face (hL : 2 ≤ L) (hx : Local (p,false) r X)
    (hq : r+2 < rad p q) : Commute (W q) X := by
  have hh (a : Bool) : r+1 < rad p (q+step a) := far_step a hq
  have hv (a b : Bool) : Commute (link q a * link (q+step a) b) X :=
    (local_link hx a (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hq))
      (Nat.lt_of_succ_lt (hh a))).mul_left (local_link hx b (Nat.lt_of_succ_lt (hh a))
      (far_step b (hh a)))
  rw [← plaquette hL,(yx_path _).adjoint]
  exact (hv false true).mul_left ((hv true false).smul_left _)

theorem defects_match (hL : 2 ≤ L) (hx : Local (p,false) r X) (hr : r+2 ≤ s)
    (hg : clear p s g) (hk : clear p s k) (hn : sector g * X * sector k ≠ 0) (q : Cell L) :
    defect g q = defect k q := by
  by_cases hq : rad p q ≤ s
  · simp [defect,hg q hq,hk q hq]
  have hf := local_face hL hx (lt_of_le_of_lt hr (lt_of_not_ge hq))
  have he := congrArg (fun U => sector g * U * sector k) hf.eq
  rw [← mul_assoc,← (path_sector (W_path hL q) g).eq,face_value hL,
    Matrix.smul_mul,Matrix.smul_mul,← mul_assoc (sector g) X,mul_assoc (sector g * X),
    face_value hL,Matrix.mul_smul] at he
  have hv := smul_left_injective ℂ hn he
  revert hv
  generalize defect g q = i
  generalize defect k q = j
  have hb : ∀ e : Bit, e = 0 ∨ e = 1 := by decide
  rcases hb i with a|a <;> rcases hb j with b|b <;> norm_num [a,b]

theorem clean_cancel (hL : 2 ≤ L) (hl : Even L) (hx : Local (p,false) r X)
    (hr : r+2 ≤ s) (hs : r < L/2) (hg : clear p s g) (hk : clear p s k)
    (hne : g ≠ k) : sector g * X * sector k = 0 := by
  by_contra hn
  have hp := far_corner hL hs (p,false)
  have h1 : sector g ≠ 0 := by intro hz; simp [hz] at hn
  have h2 : sector k ≠ 0 := by intro hz; simp [hz] at hn
  obtain ⟨T,ht,he⟩ := repair hp (clear_le hg (by omega))
  have hv := ht.repaired hL hl h1 he
  have hw := ht.repaired hL hl h2 (u := far p) (fun i hi => by
    rw [← defects_match hL hx hr hg hk hn]
    exact he i hi)
  have hd : ht.change g ≠ ht.change k := by
    intro hh
    apply hne
    apply sector_unique h1
    rw [← dress_cancel' ht.unit (sector g),← dress_cancel' ht.unit (sector k),
      ht.on_sector,ht.on_sector,hh]
  apply hn
  rw [← dress_cancel' ht.unit (sector g*X*sector k),dress_mul ht.unit,dress_mul ht.unit,
    ht.fixes hx,ht.on_sector,ht.on_sector,local_cancel hL hl hv hw hd hp hx]
  simp [dress]

end Shell
end Kitaev
