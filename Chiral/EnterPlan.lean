module

public import Chiral.InitPlan
public import Chiral.PlanIteration

/-!
# From the microscopic normal form to the last step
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

open Filter

def Prepared (P : Plan) (N l : ℕ) (x y κ : ℝ) (A : Obs L) :=
  ∃ (T V Y : Cell L → Obs L),
    Related A (exactH L x y κ + ∑ p, T p + ∑ p, (V p+Y p)) ∧
    (∀ p, (T p).IsHermitian) ∧
    (∀ p, Kills (exactH L x y κ) (E (exactH L x y κ) 1+2*P.energy N 0) (T p)) ∧
    (∀ p, Envelope p l (T p) (P.initial N) ((N:ℝ)^2)) ∧ Anchor P N l x y κ V ∧
    (∀ p, (Y p).IsHermitian) ∧ (∀ n ≤ l, ∀ p, Envelope p n (Y p) (P.gapError N) ((N:ℝ)^2))

namespace Plan
variable (P)

theorem start (hn : 6 ≤ n) (hN : Base N)
    (hc : ∀ k ≤ n+10+P.m+8, allowances k P.m N)
    (hm : NearModel x y κ) (hL : 2 ≤ L)
    (ha : AdmitsLoss (exactH L x y κ) (N^ballast 0) (P.energy N 0))
    (h : Prepared P N (n+10) x y κ A) :
    Through P N 0 n x y κ A := by
  obtain ⟨T,V,Y,hA,hT,hk,ht,hv,hY,hy⟩ := h
  have hh : (exactH L x y κ).IsHermitian := spinH_hermitian hL _ _ _ _
  have he := P.energy_pos hN 0
  have ht' (p) : Envelope p (n+10) (T p) (P.initial N) (P.radius N 0) :=
    (ht p).mono (by positivity) le_rfl (P.initial_radius hN).1
  have hs := P.start_step hN hc
  have hz := hm.start hL (by omega : 1 ≤ n+10+P.m+8) hN.one (hc _ le_rfl).2.2.2.2.1
  have hp := (Iteration.initial hh (2*P.energy N 0)).add ha le_rfl (by omega) (by positivity)
    (P.cost_base hN 0) hT ht' hk
  rw [zero_add,zero_add] at hp
  have hcost := hp.weaken (P.initial_relative hN)
  have hmove := hs.move hh hz (n := n) (by omega) (by omega) (P.positive_radius hN 0)
    (sum_herm hT) (b := P.initial N)
    ⟨T,rfl,fun p => ht' p⟩ (P.initial_speed hN) (P.time_enough hN 0)
  have hlen := P.time_enough hN 0
  have hn' : ↑(P.radius N 0) ≤ P.length N 0 := by
    have hu := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (P.radius N 0)) hN.one
    linarith only [hu,hlen,Nat.cast_nonneg (α := ℝ) (P.radius N 0)]
  have hx := hz.next (by omega) hs.nonneg hs.prev hs.ratio hs.time hN.one
    (hs.power.trans (pow_le_pow_right₀ hN.one (by omega))) (hs.radius.trans hn')
  let d := chart hh.star_eq
  refine ⟨d,V,hv.down (by omega),_,V,Y,hA,hcost,fun p => carries_self _ _ _,fun p =>
    (hv.1 p).add (hY p),hY,?_,?_,fun t hu =>
      (hx t hu).down (by omega) (zero_le_one.trans (P.length_one hN 0)),hmove⟩
  · exact fun p => ((hv.2.1 n (by omega) p).add (hy n (by omega) p)).mono (by positivity)
      (P.initial_fits hN).1 (P.initial_radius hN).2
  exact fun p => (hy n (by omega) p).mono (by positivity) (P.initial_fits hN).2 (P.initial_radius hN).2

theorem run (hn : 6 ≤ n) :
    ∃ l ≥ n, ∀ᶠ N : ℕ in atTop, ∀ x y κ, NearModel x y κ →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → ∀ A : Obs L,
        Prepared P N l x y κ A → Through P N P.last n x y κ A := by
  obtain ⟨l,hl,hi⟩ := P.iterate le_rfl hn
  refine ⟨l+10,by omega,?_⟩
  filter_upwards [hi,large_base,P.accepts (j := 0) (by omega),
    allowances_large (l+10+P.m+8) P.m] with N hh hN hs hc
  intro x y κ hm
  filter_upwards [hh _ _ _ hm,hs _ _ _ hm,eventually_ge_atTop 2] with L ha ht hL
  intro inst he A hv
  exact ha he A (P.start (hn.trans hl) hN hc hm hL (ht he) hv)

end Plan

end Schedule
end Kitaev
