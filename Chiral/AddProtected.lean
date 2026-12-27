module

public import Chiral.Protected
public import Chiral.LongLift

/-!
# Updating the relative bound after summing a layer of spin corrections
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Iteration
open Majorana FluxBound Paths Matter Shell Soft Frequency
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {H D X Y Z P Q V W : Obs L}
variable {F G : Frame (Space L)} {z w : ℂ} {t a b s e g : ℝ}

open Scale Bloch

variable {N n : ℕ} {x y κ v u : ℝ} {T : Cell L → Obs L}

def AdmitsLoss (H : Obs L) (N : ℕ) (e : ℝ) :=
  ∀ (T : Cell L → Obs L) (a : ℝ), 0 ≤ a → (∀ p, (T p).IsHermitian) →
    (∀ p, LocalSix p (T p) a ((N:ℝ)^8/e)) → (∀ p, ‖T p‖ ≤ a) →
    (∀ p, Kills H (E H 1+2*e) (T p)) →
    Bounds (∑ p, T p) (lossFactor a e N • aboveFirst H)

theorem Protected.add (h : Protected H D b a) (hl : AdmitsLoss H N e)
    (hb : 2*e ≤ b) (hn : 6 ≤ n) (hv : 0 ≤ v) (hs : v ≤ (N:ℝ)^8/e)
    (hh : ∀ p, (T p).IsHermitian) (he : ∀ p, Envelope p n (T p) u v)
    (hk : ∀ p, Kills H (E H 1+2*e) (T p)) :
    Protected H (D+∑ p, T p) (2*e) (a+lossFactor (2*u) e N) := by
  have ho (p) := ((he p).sharpen hv hn).mono hv le_rfl hs
  have ha := (ho (0,0)).nn
  have hu := hl T (2*u) ha hh (fun p => (ho p).tail) (fun p => (ho p).norm) hk
  refine ⟨h.herm,h.term.add ?_,?_,h.bound.plus hu⟩
  · change star (∑ p, T p) = _
    rw [star_sum]
    exact Finset.sum_congr rfl fun p _ => (hh p).star_eq
  intro f r hr hf
  rw [Matrix.add_mulVec,(h.kills.mono (add_le_add_right hb _)) f r hr hf,zero_add,Matrix.sum_mulVec]
  exact Finset.sum_eq_zero fun p _ => hk p f r hr hf

theorem initial (hh : H.IsHermitian) (b : ℝ) : Protected H 0 b 0 := by
  refine ⟨hh,isHermitian_zero,?_,?_⟩
  · intro x y _ _; rw [zero_mulVec]
  simp [Bounds]

theorem spin_window_large (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hκ : |κ| ≤ Patch.maxMass 80)
    (he : 0 < e) (hs : e ≤ 1/2000000) :
    ∀ᶠ L : ℕ in Filter.atTop, ∀ [NeZero L], Even L →
      SpinWindow L x y κ e (E (exactH L x y κ) 1+3*e) := by
  filter_upwards [room_large hx hy hk he 1 1] with L hr
  intro inst hl
  obtain ⟨P,hp,_⟩ := exact_window hr.1 hl hx hy hk hκ
  have hd : 3 ≤ Fintype.card (Space L) := hp.rank ▸ rank_le_card_width P
  have hv := (E_mono hp.herm (by decide : 1 ≤ 1) (by decide) hd).trans hp.third
  have hf : 4*tolerance L x y κ ≤ e :=
    exp_cut he (Patch.rate_pos hx hy hk) (by exact_mod_cast NeZero.pos L) hr.2.2.1
  unfold Paths.high at hv
  refine ⟨hr.1,hl,hx,hy,hk,hκ,he,by linarith only [hv,hf,hs],?_⟩
  unfold Paths.low
  linarith only [hv,hf,he]

end Iteration
end Kitaev
