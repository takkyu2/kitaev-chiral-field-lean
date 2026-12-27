module

public import Chiral.BoundaryErrors

/-!
# Simultaneous mixed phase and spectral readout under a variable power
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim.Boundary
open Filter Topology WeakSpin
open scoped MatrixOrder

variable {Q : Input} {X : Triple} {g : Triple → ℝ}
variable {ρ c r τ η A D e b d u t z : ℝ}

/-- The same tolerance bounds the spectroscopy error in threshold units and
the relative gap error for all detected phases. Q.q is evaluated before biasing. -/
def Readout (Q : Input) (g : Triple → ℝ) (b d : ℝ) : Prop :=
  (∀ᶠ n in atTop, |contrast Q n - 4*Q.energy*nodeFactor Q.axes*signedMass g Q| ≤
    d*Q.energy*b) ∧
  (b ≤ |signedMass g Q| ∨ (∃ᶠ n in atTop, Q.energy*b ≤ |contrast Q n|) →
    Phase Q (mixedMass g Q) d (signedMass g Q) ∧
    ∀ᶠ n in atTop, 0 < contrast Q n * signedMass g Q ∧
      |fourthGap Q n / |contrast Q n| - 1| ≤ d)

def Applies (ρ : ℝ) (g : Triple → ℝ) (ε : ℝ → ℝ) :=
  ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ Q : Input, 0 < Q.energy → Window ρ Q.axes → Q.q = q →
    Readout Q g (threshold ε q) (ε q)

theorem readout_step (hs : Spectroscopy ρ g)
    (hu : ∀ Q : Input, 0 < Q.energy → Window ρ Q.axes → |signedMass g Q| ≤ 25*Q.q^3)
    (ho : ∀ {Q : Input} {M e x y f : ℝ}, Phase Q M e x → 0 < y*x → e ≤ f → Phase Q M f y)
    (hd : 0 < d) (hd' : d ≤ 1) :
    ∀ᶠ q : ℝ in 𝓝[>] 0, q^d ≤ d ∧
      ∀ Q : Input, 0 < Q.energy → Window ρ Q.axes → Q.q = q →
        Readout Q g (q^((4:ℝ)-d)) d := by
  obtain ⟨hr,ht,ht',hη,hη'⟩ := orders hd hd'
  obtain ⟨A,δ,hA,hδ,he⟩ := hs.1 _ hη hη'
  obtain ⟨C,u,hC,hc,hm⟩ := hs.2 1 _ _ zero_lt_one hr ht ht'
  filter_upwards [self_mem_nhdsWithin,right_limit.eventually_lt_const hδ,
    right_limit.eventually_lt_const hc,error_limits hd A C] with q hq hq₁ hq₂ h
  refine ⟨h.1,?_⟩
  intro Q hk hw hQ
  subst q
  refine ⟨(he Q hk hw hq hq₁).mono fun _ h' => h'.trans (error_bound hq hk h.2.1),?_⟩
  intro hb
  have hh := hm Q hk hw hq hq₂ (by simpa only [one_mul] using hb)
  have hd₀ : C * |signedMass g Q|^(d/8) ≤ d :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hu Q hk hw) ht.le)
      hC.le).trans h.2.2
  obtain ⟨n,hn,_,hp⟩ := hh.exists
  exact ⟨ho hp (by rwa [mul_comm]) hd₀,hh.mono fun _ h' => ⟨h'.1,h'.2.1.trans hd₀⟩⟩

/-- No parameter is selected after taking the volume limit. -/
theorem choose_tolerance (hs : Spectroscopy ρ g)
    (hu : ∀ Q : Input, 0 < Q.energy → Window ρ Q.axes → |signedMass g Q| ≤ 25*Q.q^3)
    (ho : ∀ {Q : Input} {M e x y f : ℝ}, Phase Q M e x → 0 < y*x → e ≤ f → Phase Q M f y) :
    ∃ ε : ℝ → ℝ, Control ε ∧ Applies ρ g ε := by
  have hx (n : ℕ) :=
    readout_step hs hu ho (step_range n).1 (step_range n).2
  obtain ⟨f,hf,hl,hp⟩ := diagonal hx
  exact ⟨step ∘ f,⟨fun q => step_range (f q),fun _ hx _ hy hxy =>
    step_decreasing (hf hx hy hxy),step_limits.comp hl,hp.mono fun _ h => h.1⟩,
    hp.mono fun _ h => h.2⟩

end Claim.Boundary
end Kitaev
