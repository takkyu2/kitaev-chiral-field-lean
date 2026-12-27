module

public import Chiral.PlanNodes

/-!
# The input used at every step and the finite-volume hypotheses on a lift
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Schedule
open Iteration Scale Shell Soft Paths Majorana FluxBound Matter Bloch
open scoped MatrixOrder

variable {N n l j k : ℕ} {a b c x y κ : ℝ} {P : Plan}
variable {L : ℕ} [NeZero L] {p : Cell L} {A H D : Obs L} {V X Y : Cell L → Obs L}
variable {d : Chart (exactH L x y κ)}

def Anchor (P : Plan) (N l : ℕ) (x y κ : ℝ) (V : Cell L → Obs L) :=
  (∀ p, (V p).IsHermitian) ∧
  (∀ n ≤ l, ∀ p, Envelope p n (V p) (2*P.source N) ((N:ℝ)^2)) ∧
  ∃ (g : Gauge L) (R : Obs L) (x₀ y₀ : ℝ),
    Slice g x y κ R ∧ R ≠ 0 ∧ Near x₀ ∧ Near y₀ ∧ |x₀-x|+|y₀-y| ≤ P.source N ∧
    ∀ p, AtNodes g x₀ y₀ p (ballCut N ((N:ℝ)^2)) R
      (Soft.clip p (ballCut N ((N:ℝ)^2)) (V p)) (P.gapError N)

theorem Anchor.down (h : Anchor P N l x y κ V) (hn : n ≤ l) : Anchor P N n x y κ V :=
  ⟨h.1,fun k hk => h.2.1 k (hk.trans hn),h.2.2⟩

def Through (P : Plan) (N j n : ℕ) (x y κ : ℝ) (A : Obs L) : Prop :=
  ∃ (d : Chart (exactH L x y κ)) (V : Cell L → Obs L), Anchor P N n x y κ V ∧
    Reached A d V n (P.energy N j) (P.length N j) (P.length N j)
      (P.weight N j) (P.rest N j) (P.price N j)

structure OpenWindow (P : Plan) (N j n L : ℕ) [NeZero L] (x y κ : ℝ) : Prop where
  size : Base N
  step : j ≤ P.last
  cost : sumCost n+2 ≤ N
  window : SpinWindow L x y κ (P.energy N (j+1)) (E (exactH L x y κ) 1+3*P.energy N (j+1))
  room : 2*core N (P.energy N (j+1)) < L/2
  precision : Precise P.D n N (P.energy N (j+1))

theorem OpenWindow.original (h : OpenWindow P N j n L x y κ) (ha : Anchor P N l x y κ V)
    (hl : n+P.D ≤ l) (d : Chart (exactH L x y κ)) (p : Cell L) :
    Lifts (under d (E (exactH L x y κ) 1+3*P.energy N (j+1))) p (V p) n
      (P.xout N (j+1)) (P.radius N (j+1)) := by
  obtain ⟨hh,he,g,R,x₀,y₀,hg,hr,hx,hy,hxy,hv⟩ := ha
  have hN := h.size
  have hj := h.step
  have ht := P.energy_range hN (j := j+1) (by omega)
  have hu := fourth_lift h.window hg hr hx hy hxy d (he _ hl p) (hh p).star_eq ht.2.1
    (one_le_pow₀ hN.one) h.room h.precision (P.tiny_tail hN (by omega)) (P.source_small hN j) (hv p)
  exact hu.mono (by have := ht.1; positivity) (P.lead_price hN _ h.cost) (P.lift_radius hN _)

theorem OpenWindow.residual (h : OpenWindow P N j n L x y κ) (ha : Anchor P N l x y κ V)
    (hl : n+P.D ≤ l) (d : Chart (exactH L x y κ)) (p : Cell L)
    (hX : Envelope p l A (P.rest N j) (P.length N j)) (hh : A.IsHermitian) :
    Lifts (under d (E (exactH L x y κ) 1+3*P.energy N (j+1))) p A n
      (P.zout N (j+1)) (P.radius N (j+1)) := by
  obtain ⟨_,_,g,R,_,_,hg,hr,_⟩ := ha
  have hN := h.size
  have hj := h.step
  have hv := P.length_one hN j
  have ht := P.energy_range hN (j := j+1) (by omega)
  have hu := second_lift h.window hg hr d (hX.sharpen (zero_le_one.trans hv) hl) hh.star_eq
    ht.2.1 hv h.room h.precision (P.tiny_tail hN (by omega)) (P.next_small hN (by omega))
  exact hu.mono (by have := ht.1; positivity) (P.rest_price hN hj h.cost) (P.lift_radius hN _)

end Schedule
end Kitaev
