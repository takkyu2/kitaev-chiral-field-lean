module

public import Chiral.Packed
public import Chiral.AbsoluteSpectrum

/-!
# Plane waves on an unwrapped square in any flat gauge
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter Bloch Grid
open scoped MatrixOrder

variable {x y x₀ y₀ κ t u ε : ℝ} {z w α β : ℂ}
variable {L : ℕ} [NeZero L] {k : Gauge L} {p q : Cell L} {i j : Pin L}
variable {s r : ℕ} {a b : Bool}

def offset (x y : ZMod L) (s : ℕ) := (y - (x-s)).val

theorem offset_le {x y : ZMod L} (h : ringDist x y ≤ s) : offset x y s ≤ 2*s := by
  have he (m : ℕ) : (m : ZMod L).val ≤ m := by rw [ZMod.val_natCast]; exact Nat.mod_le _ _
  rcases min_le_iff.mp h with ha|ha
  · have hh : y-(x-s) = (↑(s-(x-y).val) : ZMod L) := by
      rw [Nat.cast_sub ha,ZMod.natCast_zmod_val]; abel
    rw [offset,hh]
    exact (he _).trans (by omega)
  have hh : y-(x-s) = (↑(s+(y-x).val) : ZMod L) := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val]; abel
  rw [offset,hh]
  exact (he _).trans (by omega)

def start (p : Cell L) (s : ℕ) : Cell L := (p.1-s,p.2-s)
def off (p q : Cell L) (s : ℕ) : ℕ × ℕ := (offset p.1 q.1 s,offset p.2 q.2 s)

theorem from_start (p q : Cell L) (s : ℕ) :
    q = start p s + (((off p q s).1:ZMod L),((off p q s).2:ZMod L)) := by
  simp [start,off,offset]

def waveAt (k : Gauge L) (p : Cell L) (s : ℕ) (α β : ℂ) (q : Cell L) :=
  star (gaugePhase k q * (α/twist k false)^(off p q s).1 * (β/twist k true)^(off p q s).2)

omit [NeZero L] in
theorem waveAt_unit (k : Gauge L) (p : Cell L) (s : ℕ) (q : Cell L)
    (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) : ‖waveAt k p s α β q‖ = 1 := by
  simp only [waveAt,norm_star,norm_mul,norm_pow,norm_div,gauge_unit k q,hα,hβ,Paths.twist_norm,
    div_one,one_pow,mul_one]

theorem orbital_split (k : Gauge L) (p q i : Cell L) (s : ℕ) :
    orbital k q i = wave (start p s) i / (L:ℂ) * gaugePhase k q *
        root i.1^(off p q s).1 * root i.2^(off p q s).2 := by
  have he : wave q i = wave (start p s) i *
      (root i.1^(off p q s).1 * root i.2^(off p q s).2) := by
    conv_lhs => rw [from_start p q s,wave_add]
    rw [root_pow,root_pow]
    rfl
  rw [orbital,diagonal_mul,basis,of_apply,he]
  ring

def modulation (z α : ℂ) := star (z/α) - 1

theorem mod_norm (z : ℂ) (ha : ‖α‖ = 1) : ‖modulation z α‖ = ‖z-α‖ := by
  have hh : α ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  rw [modulation,← star_one (R := ℂ),← star_sub,show z/α-1=(z-α)/α by field_simp,norm_star,norm_div,ha,div_one]

theorem mod_power (k : Gauge L) (a : Bool) (i : ZMod L) (hα : ‖α‖ = 1) (j : ℕ) :
    star (α/Paths.twist k a)^j * (1 + modulation (eigenphase k a i) α)^j =
      star (root i)^j := by
  have hn : α ≠ 0 := norm_ne_zero_iff.mp (by rw [hα]; norm_num)
  have ht : Paths.twist k a ≠ 0 := norm_ne_zero_iff.mp (by rw [Paths.twist_norm]; norm_num)
  rw [← mul_pow,modulation,add_sub_cancel,eigenphase,← star_mul' ]
  congr 2
  field_simp

theorem mod_split (k : Gauge L) (p q i : Cell L) (s : ℕ) (ha : ‖α‖ = 1) (hb : ‖β‖ = 1) :
    star (orbital k q i) = star (wave (start p s) i / (L:ℂ)) * waveAt k p s α β q *
      (1 + modulation (eigenphase k false i.1) α)^(off p q s).1 *
      (1 + modulation (eigenphase k true i.2) β)^(off p q s).2 := by
  rw [orbital_split k p q i s,waveAt]
  simp only [star_mul',star_pow]
  rw [← mod_power k false i.1 ha,← mod_power k true i.2 hb]
  ring

end Soft
end Kitaev
