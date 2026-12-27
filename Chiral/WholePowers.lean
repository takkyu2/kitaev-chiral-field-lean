module

public import Chiral.WholeWind
public import Chiral.WholeShort

/-!
# Cancellation between a winding sign and a negative Fourier exponent
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace BulkCAR
open Filter Topology Paths Effective
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {a : Bool} {i j : Label}
variable {P R U : Obs L} {x y m : ℝ} {V : Symbol}

theorem signed_power (he : Even L) (g : Gauge L) (a : Bool) (k : ZMod L)
    {z : ℤ} (h : z.natAbs < L) :
    signedWind g a z * (eigenphase g a k)^(z:ZMod L).val = eigenphase g a k ^ z := by
  unfold signedWind
  split
  next hn =>
    have hz : (((z:ZMod L).val:ℕ):ℤ) = L + z := by have := neg_coord hn h; omega
    have h₀ : eigenphase g a k ≠ 0 :=
      norm_ne_zero_iff.mp ((eigenphase_unit g a k).trans_ne one_ne_zero)
    have ht : eigenphase g a k ^ L = wind g a := by
      rw [eigenphase,mul_pow,twist_pow he,Grid.root_pow,ZMod.natCast_self,zero_mul,
        Grid.root_zero,mul_one]
    rw [← zpow_natCast,hz,zpow_add₀ h₀,zpow_natCast,ht,← mul_assoc,← sq,wind_sq,one_mul]
  next hn =>
    rw [one_mul,nonneg_coord hn h,← zpow_natCast,show (z.natAbs:ℤ) = z by omega]

theorem signed_wave (he : Even L) (g : Gauge L) (k : Cell L)
    (hi : PlaneSpin.size i.1 < L) :
    markSign g i * waveBasis L (twist g) (point L i.1) k =
      eigenphase g false k.1 ^ i.1.1 * eigenphase g true k.2 ^ i.1.2 / L := by
  obtain ⟨hx,hy⟩ := max_lt_iff.mp hi
  rw [← signed_power he g false _ hx,← signed_power he g true _ hy,markSign,waveBasis,of_apply,
    mul_mul_mul_comm (signedWind g false _),← mul_div_assoc]
  rfl

theorem natural_kernel (V : Symbol) (u v : ℕ × ℕ) (a b : Fin 2) (t : Momentum) :
    kernel V ((u.1,u.2),a) ((v.1,v.2),b) t = Effective.kernel V v u b a t := by
  simp only [kernel,mode,Effective.kernel,Effective.mode,zpow_natCast]

theorem natural_pair (V : Symbol) (u v : ℕ × ℕ) (a b : Fin 2) :
    pairing V ((u.1,u.2),a) ((v.1,v.2),b) = planePairs V (u,a) (v,b) := by
  simp only [pairing,natural_kernel,planePairs,coefficient]

end BulkCAR
end Kitaev
