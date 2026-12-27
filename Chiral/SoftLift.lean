module

public import Chiral.SoftClose
public import Chiral.OrbitAccuracy

/-!
# A localized spin representative which agrees up to a real scalar
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter Bloch
open scoped MatrixOrder

open scoped Kronecker
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {p q : Cell L} {g k : Gauge L}
variable {s r n m j l w : ℕ} {x y κ t u a b c ε : ℝ}
variable {X Y P R T : Obs L} {G B E : Op (Pin L)}

open Scale

def Lifts (U : Obs L) (p : Cell L) (X : Obs L) (l : ℕ) (a v : ℝ) :=
  ∃ Y z, star Y = Y ∧ star z = z ∧ Matches U X Y z ∧ Envelope p l Y a v

variable {D N K : ℕ} {U : Obs L} {v v' : ℝ}

def Precise (D l N : ℕ) (t : ℝ) : Prop :=
  1 ≤ N ∧ ∃ n c, MaskCost n c ∧ price c t (core N t) N (outer N t) n ≤ 1/(N:ℝ)^D ∧
      ∀ s ≤ outer N t, Sizes s (core N t) N (outer N t) n l

theorem precise_eventually (K D l : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ t : ℝ, 0 < t → t ≤ 1 → 1 ≤ (N:ℝ)^K*t → Precise D l N t := by
  filter_upwards [prices K D l,Filter.eventually_ge_atTop 1] with N h hN
  exact fun t ht hu hb => ⟨hN,h t ht hu hb⟩

theorem Lifts.mono (h : Lifts U p X l a v) (hv : 0 ≤ v) (ha : a ≤ b) (hu : v ≤ v') :
    Lifts U p X l b v' := by
  obtain ⟨Y,z,hh,hz,he,hY⟩ := h
  exact ⟨Y,z,hh,hz,he,hY.mono hv ha hu⟩

theorem Lifts.add (h : Lifts U p X l a v) (h' : Lifts U p Y l b v) :
    Lifts U p (X+Y) l (a+b) v := by
  obtain ⟨A,z,hh,hz,he,hY⟩ := h
  obtain ⟨B,w,hH,hw,hE,hB⟩ := h'
  refine ⟨A+B,z+w,by rw [star_add,hh,hH],by rw [star_add,hz,hw],?_,hY.add hB⟩
  unfold Matches at *
  rw [add_smul,show A+B+(z • (1:Obs L)+w • (1:Obs L))-(X+Y) =
    (A+z • (1:Obs L)-X)+(B+w • (1:Obs L)-Y) by abel,mul_add,add_mul,he,hE,add_zero]

theorem Lifts.same (U : Obs L) (h : Envelope p l X a v) (hh : star X = X) : Lifts U p X l a v :=
  ⟨X,0,hh,star_zero _,by simp [Matches],h⟩

theorem short_lift (h : SpinWindow L x y κ t u) (hp : Slice k x y κ P) (hn : P ≠ 0)
    (d : Chart (exactH L x y κ)) (hX : Local (p,false) s X) (hh : star X = X)
    (ht : t ≤ 1) (hr : 2*core N t < L/2) (hs : s ≤ outer N t) (hc : Precise D l N t)
    (ha : ‖centered k p P (hardAt k x y κ t) X‖ ≤ a)
    (hb : ‖X‖/(N:ℝ)^D ≤ a) :
    Lifts (under d u) p X l (sumCost l*a) (64*((N:ℝ)^2/t)) := by
  obtain ⟨hN,n,c,hc,he,hg⟩ := hc
  have hv := (mul_le_mul_of_nonneg_right he (norm_nonneg X)).trans
    (le_trans (le_of_eq (by ring : 1/(N:ℝ)^D*‖X‖ = ‖X‖/(N:ℝ)^D)) hb)
  obtain ⟨Y,hH,hM,hE⟩ := soft_close h hp hn d hX hh hr hc (hg s hs) ha hv
  exact ⟨Y,_,hH,star_mean hp hh,hM,hE.mono (by positivity) le_rfl (core_le hN h.positive ht)⟩

end Soft
end Kitaev
