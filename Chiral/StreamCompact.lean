module

public import Chiral.StreamSplit

/-!
# Simultaneous cofinal limits of bounded coefficients on a fixed patch
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace BulkCAR
open Filter Topology WeakSpin SpinLimit PlaneSpin
open scoped MatrixOrder

variable {Q : Input} {b c : ℝ} {s r : ℕ} {T : Tower Q}
variable {A B : Stream T} {X Y : Expr}

open Pauli

theorem empty_fixed {r : ℕ} (h : Covered A ∅) (hb : Budget A) :
    ∃ X : Expr, X.span ≤ r ∧ Fixed A X := by
  let z (n : ℕ) : Space (T.L n) := fun _ => false
  let c (n : ℕ) := A n (z n) (z n)
  have he : ∀ᶠ n in cofinal, A n = c n • 1 := by
    filter_upwards [h] with n hn
    obtain ⟨d,hd⟩ := commutant (fun i => hn i (by simp))
    have hc : c n = d := by simp [c,hd]
    rwa [hc]
  obtain ⟨b,hb⟩ := hb
  have hv : ∀ᶠ n in cofinal, ‖c n‖ ≤ b := by
    filter_upwards [he,hb] with n hn hm
    rwa [hn,norm_smul,norm_one,mul_one] at hm
  obtain ⟨d,hd⟩ := select_scalar c b hv
  exact ⟨.scale d .one,Nat.zero_le _,Fixed.const hd he⟩

def character (i : Key) : Letter := (i.1,if !i.2 then 2 else 0)

theorem reconstruct (A : Stream T) (i : Key) :
    (fun n => (2:ℂ)⁻¹ • (evenPart A i n + (T.view n).atom (character i) * oddPart A i n)) = A := by
  funext n
  change (2:ℂ)⁻¹ • (A n + swap (key T n i) (A n) +
    gen (dual (key T n i)) * (gen (dual (key T n i)) * (A n - swap (key T n i) (A n)))) = _
  rw [← mul_assoc,(reflect _).sq,one_mul,show A n + swap (key T n i) (A n) +
      (A n - swap (key T n i) (A n)) = (2:ℂ) • A n by rw [two_smul]; abel,
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem fixed_keys (S : Finset Key) (hS : ∀ i ∈ S, size i.1.1 ≤ r)
    (h : Covered A S) (hb : Budget A) : ∃ X : Expr, X.span ≤ r ∧ Fixed A X := by
  induction S using Finset.induction_on generalizing A with
  | empty => exact empty_fixed h hb
  | @insert i S _ ih =>
    have hk (j) (hj : j ∈ S) := hS j (Finset.mem_insert_of_mem hj)
    obtain ⟨X,hX,hx⟩ := ih hk h.split.1 (hb.split _).1
    obtain ⟨Y,hY,hy⟩ := ih hk h.split.2 (hb.split _).2
    have hv := (Fixed.add hx (Fixed.atom hy (character i))).scale (2:ℂ)⁻¹
    rw [reconstruct] at hv
    refine ⟨_,?_,hv⟩
    exact max_le hX (max_le (hS i (Finset.mem_insert_self _ _)) hY)

end BulkCAR
end Kitaev
