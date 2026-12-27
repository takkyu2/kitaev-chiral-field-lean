module

public import Chiral.Reach

/-!
# Contractive truncation at successive radii, with additive errors
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Scale
open Paths Propagation Pauli Frequency
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p q o : Cell L} {s r m n j B k : ℕ}
variable {X Y Z A C : Obs L} {u v w a b c t : ℝ}

variable {T S : Obs L → Obs L} {d e g z : ℝ}

structure Walk (T : Obs L → Obs L) (n m : ℕ) (d : ℝ) : Prop where
  iso : ∀ X Y, ‖T X - T Y‖ = ‖X-Y‖
  norm : ∀ X, ‖T X‖ = ‖X‖
  approx : ∀ {p : Cell L} {s : ℕ} {X : Obs L}, Local (p,false) s X → ∀ j : ℕ,
    ∃ Y, Local (p,false) (s+m*j) Y ∧ ‖Y‖ ≤ ‖X‖ ∧
      ‖T X-Y‖*((j:ℝ)+1)^n ≤ m*(2*‖X‖*((↑(s+m*j):ℝ)+1)^8*d^n)

theorem Walk.start (L n : ℕ) [NeZero L] (d : ℝ) : Walk (id : Obs L → Obs L) n 0 d := by
  refine ⟨fun _ _ => rfl,fun _ => rfl,?_⟩
  intro p s X hl j
  exact ⟨X,by simpa using hl,le_rfl,by simp⟩

theorem Walk.succ (h : Walk T n m d) (hd : 0 ≤ d) (hs : Reach S n d) :
    Walk (S ∘ T) n (m+1) d := by
  refine ⟨fun X Y => (hs.iso _ _).trans (h.iso X Y),fun X => (hs.norm _).trans (h.norm X),?_⟩
  intro p s X hl j
  obtain ⟨Y,hy,hb,he⟩ := h.approx hl j
  let r := s+(m+1)*j
  have hr : s+m*j ≤ r := by dsimp [r]; rw [add_mul,one_mul]; omega
  have hh := hs.tail hy hr
  rw [show width (s+m*j) r = (j:ℝ)+1 by
    dsimp [width,r]; rw [add_mul,one_mul,show s+(m*j+j)-(s+m*j) = j by omega]] at hh
  have hc := cut_spec (p,false) r (S Y)
  refine ⟨_,hc.1,hc.2.2.1.trans ((hs.norm _).trans_le hb),?_⟩
  apply (mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub (S (T X)) (S Y) _)
    (by positivity)).trans
  rw [add_mul,hs.iso,Nat.cast_succ,add_mul ((m:ℝ)) 1,one_mul]
  apply add_le_add
  · apply he.trans
    gcongr
  apply hh.trans
  gcongr

theorem split_width (hm : 0 < m) (s r : ℕ) :
    width s r ≤ (m:ℝ)*((↑((r-s)/m):ℝ)+1) := by
  unfold width
  exact_mod_cast (show r-s+1 ≤ m*((r-s)/m+1) by
    rw [mul_add,mul_one]
    have := Nat.mod_add_div (r-s) m
    have := Nat.mod_lt (r-s) hm
    omega)

theorem Walk.finish (h : Walk T n m d) (hm : 0 < m) (hd : 0 ≤ d)
    (hc : 2*(m:ℝ) ≤ c^n) : Reach T n (m*c*d) := by
  refine ⟨h.iso,h.norm,?_⟩
  intro p s r X hl hr
  let j := (r-s)/m
  obtain ⟨Y,hy,_,he⟩ := h.approx hl j
  have hv : s+m*j ≤ r := by have : m*j ≤ r-s := Nat.mul_div_le _ _; omega
  apply (mul_le_mul (loss_app (widen hy hv) (T X))
    (pow_le_pow_left₀ (width_pos s r).le (split_width hm s r) n)
    (pow_nonneg (width_pos s r).le _) (by positivity)).trans
  rw [mul_pow]
  calc
    _ = 2*(m:ℝ)^n*(‖T X-Y‖*((j:ℝ)+1)^n) := by dsimp [j]; ring
    _ ≤ 2*(m:ℝ)^n*(m*(2*‖X‖*((↑(s+m*j):ℝ)+1)^8*d^n)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = 2*‖X‖*((↑(s+m*j):ℝ)+1)^8*(m:ℝ)^n*d^n*(2*m) := by ring
    _ ≤ 2*‖X‖*((r:ℝ)+1)^8*(m:ℝ)^n*d^n*c^n := by
      apply mul_le_mul _ hc (by positivity) (by positivity)
      gcongr
    _ = _ := by rw [mul_pow,mul_pow]; ring

theorem Reach.compose (hs : Reach S n d) (ht : Reach T n d) (hn : 1 ≤ n) (hd : 0 ≤ d) :
    Reach (S ∘ T) n (8*d) := by
  have hw := ((Walk.start L n d).succ hd ht).succ hd hs
  have hh : 2*(↑(2:ℕ):ℝ) ≤ 4^n := by
    norm_num
    exact le_self_pow₀ (by norm_num) (by omega)
  simpa only [Function.comp_id,show (0+1+1:ℕ)=2 by decide,Nat.cast_ofNat,show (2:ℝ)*4 = 8 by norm_num] using
    hw.finish (by decide) hd hh

end Scale
end Kitaev
