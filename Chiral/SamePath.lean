module

public import Chiral.PhysicalSystem

/-!
# Comparing all prefixes of the spin paths on a common sector
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Wick
open Frequency
open scoped MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d] {A B C X Y V W Z P : Op d}

open Coupled
variable {a b c : Axis} {R T H : Op d} {L G : Axis → Op d}

structure Same (P A B : Op d) : Prop where
  action : A * P = B * P
  stable : Commute B P

omit [DecidableEq d] in
theorem Same.mul (h : Same P A B) (k : Same P V W) : Same P (A*V) (B*W) :=
  ⟨by rw [mul_assoc,k.action,k.stable.eq,← mul_assoc,h.action,mul_assoc,
      ← k.stable.eq,mul_assoc],h.stable.mul_left k.stable⟩

omit [DecidableEq d] in
theorem Same.add (h : Same P A B) (k : Same P V W) : Same P (A+V) (B+W) :=
  ⟨by rw [add_mul,add_mul,h.action,k.action],h.stable.add_left k.stable⟩

omit [DecidableEq d] in
theorem Same.sub (h : Same P A B) (k : Same P V W) : Same P (A-V) (B-W) :=
  ⟨by rw [sub_mul,sub_mul,h.action,k.action],h.stable.sub_left k.stable⟩

omit [DecidableEq d] in
theorem Same.neg (h : Same P A B) : Same P (-A) (-B) :=
  ⟨by rw [neg_mul,neg_mul,h.action],h.stable.neg_left⟩

omit [DecidableEq d] in
theorem Same.scale (h : Same P A B) (z : ℂ) : Same P (z • A) (z • B) :=
  ⟨by rw [Matrix.smul_mul,Matrix.smul_mul,h.action],h.stable.smul_left _⟩

theorem Same.one (P : Op d) : Same P 1 1 := ⟨rfl,Commute.one_left _⟩

end Wick

namespace Wick
open Paths Majorana Coupled Patch FluxBound Frequency
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {g : Gauge L} {i j : Site L} {p : Cell L}

theorem arms_same (hl : Even L) (hg : nflux g = 0) (hp : periodic g)
    (i : Site L) (a : Axis) :
    Same (sector g) (arm i a) (linkAt (rails g) i a) :=
  ⟨(rail_arm hl hg hp i a).symm,rail_link_comm _ _ _⟩

theorem rays_same (hL : 2^246 ≤ L) (hl : Even L) (hg : nflux g = 0)
    (hp : periodic g) (i : Site L) (a : Axis) :
    Same (sector g) (edgeRay g i a) (fixedRay g i a) := by
  have hh : fixedRay g i a * sector g = fixedRay g i a := by
    rw [fixedRay,mul_assoc,(sector_proj g).isIdempotentElem.eq]
  exact ⟨(ray_eq hL hl hg hp _ _).trans hh.symm,hh.trans (fixedRay_support _ _ _).symm⟩

theorem explicit_same (hl : Even L) (hg : nflux g = 0) (hp : periodic g)
    (i : Site L) (a : Axis) :
    Same (sector g) (-(tripleSpin i a)) (explicit (linkAt (rails g) i) a) := by
  have hh := ((arms_same hl hg hp i a).mul (arms_same hl hg hp i (a+1))).scale Complex.I
  rw [arm_product,smul_smul,Complex.I_mul_I,neg_one_smul] at hh
  exact hh

theorem path_same (hL : 2^246 ≤ L) (hl : Even L) (hg : nflux g = 0)
    (hp : periodic g) (i : Site L) (a b c : Axis) :
    Same (sector g) (-(pathTerm (exactRay g) i a b c))
      (response (linkAt (rails g) i) (fixedRay g i) a b c) := by
  have hS : 2 ≤ L := le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL
  have hz : Same (sector g) (flat L) 1 :=
    ⟨(flat_sector hS hg).trans (one_mul _).symm,Commute.one_left _⟩
  have hh := arms_same hl hg hp i
  have hu := rays_same hL hl hg hp i
  have he := ((((((hz.mul ((Same.one _).add (hh a))).mul (hu a)).mul
    ((Same.one _).sub (hh b))).mul (hu c)).mul ((Same.one _).add (hh c))).mul hz).scale
    (-orientation a b)
  simp only [pathTerm,response,path,termY,star_mul,star_add,star_one,link_star (rail_legs hp),
    fixedRay_star hL hl hg,neg_smul,mul_assoc]
  simpa only [edgeRay,neg_smul,one_mul,mul_one,mul_assoc] using he

end Wick
end Kitaev
