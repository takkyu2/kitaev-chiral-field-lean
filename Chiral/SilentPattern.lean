module

public import Chiral.SilentFan

/-!
# The same period-three wave vanishes at the reference star and at the far star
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

open Wick

abbrev Dye (L : ℕ) := ZMod L →+* ZMod 3
abbrev home (L : ℕ) [NeZero L] : Site L := (0,false)
abbrev away (L : ℕ) [NeZero L] : Site L := (far 0,false)
def realLeg (u : Dye L) (b c : Bool) :=
  pattern u 0 b (Wick.tone c)
def silentLeg (u : Dye L) := anchor u (home L)

variable {s : ℝ} {c : Bool}

theorem real_probe (u : Dye L) (c : Bool) :
    realLeg u true c = probe u (home L) c := by
  simp [probe,polar,realLeg]

theorem silent_expand (u : Dye L) :
    silentLeg u = realLeg u false false-realLeg u false true := by
  funext i
  simp [silentLeg,anchor,realLeg,pattern]
  split <;> simp

theorem away_match (u : Dye L) : silentLeg u = anchor u (away L) := by
  funext i
  simp [silentLeg,anchor,pattern,paint,far]

theorem arm_delay (hL : 2 ≤ L) : away L ≠ home L := by
  have he := (far_corner hL (r := 0) (by omega) (home L)).1
  intro hh
  have hv : far (0 : Cell L) = 0 := congrArg Prod.fst hh
  change 0 < ringDist (0:ZMod L) (far (0:Cell L)).1 at he
  simp [hv,ringDist] at he

theorem build_guard (hL : 2 ≤ L) (hl : Even L) (hg : nflux g = 0) (hp : periodic g)
    (u : Dye L) :
    ∃ s : ℝ, 0 < s ∧ Guard g (s • silentLeg u) (home L) (away L) := by
  obtain ⟨s,hs,ht⟩ := normalizer (anchor_nonzero u (home L))
  have he (i : Site L) (hh : silentLeg u = anchor u i) : Silent i (s • silentLeg u) := by
    refine ⟨?_,ht,?_,fun a => ?_⟩
    · rw [hh]; exact (anchor_null _ _).scale _
    · rw [hh,Pi.smul_apply,anchor_center,smul_zero]
    rw [hh,Pi.smul_apply,anchor_spoke,smul_zero]
  refine ⟨s,hs,hL,hl,hg,hp,he _ rfl,he _ (away_match _),arm_delay hL,?_⟩
  intro a
  simp [away,nbr]

theorem probe_drive (u : Dye L) (s : ℝ) (c : Bool) :
    Wick.Drive (home L) (s • silentLeg u) (realLeg u true c) (if c then Wick.y else Wick.x) := by
  rw [real_probe]
  refine ⟨probe_null _ _ _,probe_center _ _ _,fun j => ?_,fun a => probe_local _ _ _ _⟩
  rw [Pi.smul_apply,smul_eq_mul,mul_assoc,silentLeg,probe_orth,mul_zero]

end PlaneSpin
end Kitaev
